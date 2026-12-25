# Compile the proofs from source and check the theorem axiom dependencies.
param([string]$Mathlib)
$ErrorActionPreference = 'Stop'
$oldPath = $env:LEAN_PATH
$oldToolchain = $env:ELAN_TOOLCHAIN
$oldSearch = $env:Path
Push-Location -LiteralPath $PSScriptRoot
try {
    if (-not (Get-Command lean -ErrorAction SilentlyContinue)) {
        $env:Path = "$HOME\.elan\bin;$env:Path"
    }
    $env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.24.0'
    $build = [IO.Directory]::CreateDirectory((Join-Path $PSScriptRoot '.lake\checked')).FullName
    $deps = if ($Mathlib) { (Resolve-Path -LiteralPath $Mathlib).Path } else { $PSScriptRoot }
    Push-Location -LiteralPath $deps
    try {
        $libs = lake env powershell -NoProfile -Command '$env:LEAN_PATH'
        if ($LASTEXITCODE -ne 0) { throw 'Cannot obtain LEAN_PATH from Lake.' }
        $env:LEAN_PATH = "$build;" + (($libs.Trim() -split ';' | ForEach-Object {
            if ([IO.Path]::IsPathRooted($_)) { $_ } else { [IO.Path]::GetFullPath((Join-Path $deps $_)) }
        }) -join ';')
    } finally { Pop-Location }

    lean --version
    $targets = [ordered]@{
        Packing = @('lower_bound')
        ShellBound = @('shell_lower_bound')
        BetterBound = @('better_bound')
        Hybrid = @('hybrid_conditional', 'variable_pair')
    }
    foreach ($unit in $targets.Keys) {
        $source = "$unit.lean"
        if (Select-String -LiteralPath $source -Pattern '\b(sorry|admit|axiom|native_decide)\b' -Quiet) {
            throw "Unexpected proof escape in $source"
        }
        $result = lean -o (Join-Path $build "$unit.olean") $source
        $status = $LASTEXITCODE
        $result
        if ($status -ne 0) { throw "Compilation failed for $source" }
        foreach ($theorem in $targets[$unit]) {
            $expected = "'Hundred.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if ($result -notcontains $expected) { throw "Unexpected axiom report for Hundred.$theorem" }
        }
    }
} finally {
    $env:LEAN_PATH = $oldPath
    $env:ELAN_TOOLCHAIN = $oldToolchain
    $env:Path = $oldSearch
    Pop-Location
}
