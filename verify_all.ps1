param(
    [string]$ElanHome = "E:\Tools\elan",
    [string]$PythonExe = "python",
    [switch]$BuildAnalytic,
    [switch]$IncludeDim4,
    [switch]$CompilePdf
)

$ErrorActionPreference = "Stop"
$Root = Split-Path -Parent $MyInvocation.MyCommand.Path
$AllowedAxioms = @("propext", "Classical.choice", "Quot.sound")

function Test-AxiomAuditOutput {
    param(
        [string]$RawOutput,
        [string[]]$ExpectedDecls,
        [string]$Label
    )
    if ($RawOutput -match '(?im)(?:^|\s)(?:warning|error):') {
        throw ("{0} contains a compiler warning or error." -f $Label)
    }
    $Collapsed = $RawOutput -replace "`r?`n\s+", " "
    $AuditMatches = [regex]::Matches($Collapsed, "'([^']+)' (depends on axioms: \[([^\]]+)\]|does not depend on any axioms)")
    $ObservedList = @()
    $BadAxioms = @()
    foreach ($m in $AuditMatches) {
        $declName = $m.Groups[1].Value
        $ObservedList += $declName
        if ($m.Groups[3].Success) {
            $axList = $m.Groups[3].Value -split "," | ForEach-Object { $_.Trim() } | Where-Object { $_ -ne "" }
            foreach ($ax in $axList) {
                if ($AllowedAxioms -cnotcontains $ax) {
                    $BadAxioms += ("{0}: {1}" -f $declName, $ax)
                }
            }
        }
    }
    $ObservedUnique = $ObservedList | Sort-Object -CaseSensitive -Unique
    if ($ObservedList.Count -ne $ObservedUnique.Count) {
        throw ("{0}: duplicate declaration(s) in #print axioms output ({1} total vs {2} unique)." -f $Label, $ObservedList.Count, $ObservedUnique.Count)
    }
    $MissingDecls = $ExpectedDecls | Where-Object { $ObservedUnique -cnotcontains $_ }
    $ExtraDecls = $ObservedUnique | Where-Object { $ExpectedDecls -cnotcontains $_ }
    if ($MissingDecls.Count -gt 0 -or $ExtraDecls.Count -gt 0) {
        throw ("{0}: declaration set mismatch! Missing: [{1}]; Extra: [{2}]" -f $Label, ($MissingDecls -join ", "), ($ExtraDecls -join ", "))
    }
    if ($BadAxioms.Count -gt 0) {
        throw ("{0}: strict axiom whitelist violation(s): {1}" -f $Label, ($BadAxioms -join "; "))
    }
    Write-Host ("{0} PASSED ({1}/{2} exact declaration names matched; 0 warnings; ONLY propext/Classical.choice/Quot.sound)." -f $Label, $ObservedUnique.Count, $ExpectedDecls.Count) -ForegroundColor Green
}

Write-Host "=== [1/4] Independent Python Verification of Finite Instances & Exact Certificates ===" -ForegroundColor Cyan
Push-Location (Join-Path $Root "scripts")
& $PythonExe "wcnt_96_12_37smooth.py"
if ($LASTEXITCODE -ne 0) { throw "Python verification failed: wcnt_96_12_37smooth.py." }
& $PythonExe "verify_paper3_clique_collapse.py"
if ($LASTEXITCODE -ne 0) { throw "Python verification failed: verify_paper3_clique_collapse.py." }
& $PythonExe "verify_paper3_3d_poly.py"
if ($LASTEXITCODE -ne 0) { throw "Python verification failed: verify_paper3_3d_poly.py." }
if ($IncludeDim4) {
    Write-Host "--- Running alternative 1,144-slab interval verification (earlier Paper IV proof) ---" -ForegroundColor Yellow
    & $PythonExe "verify_paper3_dim4_gap.py"
    if ($LASTEXITCODE -ne 0) { throw "Python verification failed: verify_paper3_dim4_gap.py." }
} else {
    Write-Host "Note: pass -IncludeDim4 to also run the ~80-min 1,144-slab 4D interval verifier (verify_paper3_dim4_gap.py)." -ForegroundColor Yellow
}
Pop-Location

Write-Host "`n=== [2/4] Clean Zero-Dependency Lean 4 Build & Strict-Whitelist #print axioms Audit (lean/) ===" -ForegroundColor Cyan
if (Test-Path (Join-Path $ElanHome "bin\lake.exe")) {
    $env:ELAN_HOME = $ElanHome
    $env:PATH = (Join-Path $ElanHome "bin") + ";" + $env:PATH
    $LakeExe = Join-Path $ElanHome "bin\lake.exe"
} else {
    $LakeExe = "lake"
}
Push-Location (Join-Path $Root "lean")
$ExpectedDiscrete = Get-Content -Encoding UTF8 "AuditAxioms.lean" |
    Where-Object { $_ -match '^#print axioms (\S+)' } |
    ForEach-Object { "WcntSmoothGaps." + $Matches[1] } |
    Sort-Object -CaseSensitive -Unique
if ($ExpectedDiscrete.Count -ne 69) {
    throw ("Expected 69 unique #print axioms lines in lean/AuditAxioms.lean, found {0}." -f $ExpectedDiscrete.Count)
}
& $LakeExe clean | Out-Null
if ($LASTEXITCODE -ne 0) { throw "lake clean failed in lean/ with exit code $LASTEXITCODE." }
$LeanOut = & $LakeExe build 2>&1 | Out-String
Write-Host $LeanOut
if ($LASTEXITCODE -ne 0) { throw "Lean 4 build failed in lean/." }
Test-AxiomAuditOutput -RawOutput $LeanOut -ExpectedDecls $ExpectedDiscrete -Label "lean/ (zero-dependency)"
Pop-Location

Write-Host "`n=== [3/4] Mathlib4 Continuous-Analysis Lean 4 Audit (lean_analytic/) ===" -ForegroundColor Cyan
Push-Location (Join-Path $Root "lean_analytic")
$ExpectedAnalytic = Get-Content -Encoding UTF8 "AuditAnalyticAxioms.lean" |
    Where-Object { $_ -match '^#print axioms (\S+)' } |
    ForEach-Object { $Matches[1] } |
    Sort-Object -CaseSensitive -Unique
if ($ExpectedAnalytic.Count -ne 1104) {
    throw ("Expected 1104 unique #print axioms lines in lean_analytic/AuditAnalyticAxioms.lean, found {0}." -f $ExpectedAnalytic.Count)
}
if ($BuildAnalytic) {
    $BuildLib = Join-Path (Get-Location) ".lake\build\lib\lean"
    $BuildIr = Join-Path (Get-Location) ".lake\build\ir"
    Remove-Item -Recurse -Force -ErrorAction SilentlyContinue `
        (Join-Path $BuildLib "MaynardTaoAnalytic"), `
        (Join-Path $BuildLib "MaynardTaoAnalytic.olean"), `
        (Join-Path $BuildLib "MaynardTaoAnalytic.ilean"), `
        (Join-Path $BuildLib "AuditAnalyticAxioms.olean"), `
        (Join-Path $BuildLib "AuditAnalyticAxioms.ilean"), `
        (Join-Path $BuildIr "MaynardTaoAnalytic"), `
        (Join-Path $BuildIr "MaynardTaoAnalytic.c"), `
        (Join-Path $BuildIr "AuditAnalyticAxioms.c")
    $AnalyticOut = & $LakeExe build MaynardTaoAnalytic AuditAnalyticAxioms 2>&1 | Out-String
    Write-Host $AnalyticOut
    if ($LASTEXITCODE -ne 0) { throw "Lean 4 build failed in lean_analytic/." }
    Test-AxiomAuditOutput -RawOutput $AnalyticOut -ExpectedDecls $ExpectedAnalytic -Label "lean_analytic/ (live Mathlib4 rebuild)"
} else {
    $LogPath = Join-Path (Get-Location) "BUILD_AND_AXIOM_AUDIT.log"
    if (-not (Test-Path $LogPath)) { throw "Missing lean_analytic/BUILD_AND_AXIOM_AUDIT.log." }
    $LogText = Get-Content -Raw -Encoding UTF8 $LogPath
    Test-AxiomAuditOutput -RawOutput $LogText -ExpectedDecls $ExpectedAnalytic -Label "lean_analytic/ (BUILD_AND_AXIOM_AUDIT.log audit)"
    Write-Host "Note: pass -BuildAnalytic (after 'lake exe cache get' in lean_analytic/) to execute a full live Mathlib4 rebuild here." -ForegroundColor Yellow
}
Pop-Location

if ($CompilePdf) {
    Write-Host "`n=== [4/4] LaTeX PDF Compilation Check (Papers I, II, III & IV) ===" -ForegroundColor Cyan
    $PdfLatex = Get-Command pdflatex -ErrorAction SilentlyContinue | Select-Object -ExpandProperty Source
    if (-not $PdfLatex -and (Test-Path "C:\texlive\2021\bin\win32\pdflatex.exe")) {
        $PdfLatex = "C:\texlive\2021\bin\win32\pdflatex.exe"
    }
    if (-not $PdfLatex) { throw "pdflatex not found in PATH." }

    $Papers = @(
        @{ Dir = "paper1"; Base = "paper1_maynard_tao_spectral_theory_2026" },
        @{ Dir = "paper2"; Base = "paper2_chromatic_polytopes_smooth_prime_gaps_2026" },
        @{ Dir = "paper3"; Base = "paper3_clique_collapse_and_weighted_deletion_2026" },
        @{ Dir = "paper4"; Base = "paper4_asymptotics_and_upper_spectrum_2026" }
    )
    foreach ($p in $Papers) {
        Write-Host ("--- Compiling {0}/{1}.tex ---" -f $p.Dir, $p.Base) -ForegroundColor Yellow
        Push-Location (Join-Path $Root $p.Dir)
        $texFile = $p.Base + ".tex"
        & $PdfLatex -interaction=nonstopmode -halt-on-error $texFile | Out-Null
        & $PdfLatex -interaction=nonstopmode -halt-on-error $texFile | Out-Null
        $TexOut = & $PdfLatex -interaction=nonstopmode -halt-on-error $texFile | Out-String
        if ($LASTEXITCODE -ne 0) { throw ("pdflatex compilation failed on {0}." -f $texFile) }
        $StatusLines = ($TexOut -split "`r?`n") | Where-Object { $_ -match "Output written|Warning|warning|Overfull|Underfull|Error" }
        Write-Host ($StatusLines -join "`n")
        $BadLines = ($TexOut -split "`r?`n") | Where-Object { $_ -match "Warning|warning|Overfull|Underfull|Error" }
        Remove-Item -Force -ErrorAction SilentlyContinue ($p.Base + ".aux"), ($p.Base + ".log"), ($p.Base + ".out")
        Pop-Location
        if ($BadLines.Count -gt 0) {
            throw ("LaTeX pass 3 reported warnings or overfull/underfull boxes on {0}." -f $texFile)
        }
        Write-Host ("{0}.pdf PASSED (0 errors, 0 warnings, 0 overfull/underfull)." -f $p.Base) -ForegroundColor Green
    }
} else {
    Write-Host "`n=== [4/4] Skipped pdflatex (pass -CompilePdf to rebuild all four PDFs) ===" -ForegroundColor Yellow
}

Write-Host "`nALL VERIFICATION CHECKS PASSED (69 discrete + 1104 continuous = 1173 audited Lean 4 declarations)." -ForegroundColor Green
