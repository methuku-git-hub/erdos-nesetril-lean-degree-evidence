module
public import ENReplay.Numeric.DegreeEvidence.Inputs0Part001
meta import ENReplay.KernelRfl
public import ENReplay.RunCollect
meta import ENReplay.ReplayLiteral
public import EN.Certificate.ReplayStagedMerge
public import ENReplay.Batches.Degree.B0168
public import ENReplay.Batches.Degree.B0172
public import ENReplay.Batches.Degree.B0176
public import ENReplay.Batches.Degree.B0180
public import ENReplay.Batches.Degree.B0184
public import ENReplay.Batches.Degree.B0188

@[expose] public section

/- ENReplay.Coefficients.DegreeSource10752 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource10752

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows10752.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource10752
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource10768

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows10768.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource10768
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource10784

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows10784.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource10784
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource10800

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows10800.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource10800
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource10816

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows10816.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource10816
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource10832

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows10832.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource10832
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource10848

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows10848.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource10848
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource10864

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows10864.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource10864
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource10880

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows10880.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource10880
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource10896

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows10896.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource10896
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource10912

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows10912.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource10912
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource10928

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows10928.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource10928
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource10944

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows10944.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource10944
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource10960

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows10960.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource10960
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource10976

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows10976.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource10976
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource10992

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows10992.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource10992
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11008

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11008.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11008
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11024

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11024.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11024
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11040

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11040.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11040
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11056

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11056.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11056
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11072

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11072.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11072
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11088

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11088.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11088
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11104

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11104.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11104
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11120

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11120.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11120
end
end

/- ENReplay.Coefficients.DegreeSource11136 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11136

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11136.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11136
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11152

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11152.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11152
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11168

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11168.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11168
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11184

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11184.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11184
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11200

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11200.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11200
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11216

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11216.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11216
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11232

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11232.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11232
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11248

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11248.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11248
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11264

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11264.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11264
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11280

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11280.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11280
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11296

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11296.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11296
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11312

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11312.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11312
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11328

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11328.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11328
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11344

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11344.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11344
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11360

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11360.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11360
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11376

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11376.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11376
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11392

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11392.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11392
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11408

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11408.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11408
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11424

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11424.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11424
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11440

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11440.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11440
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11456

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11456.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11456
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11472

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11472.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11472
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11488

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11488.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11488
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11504

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11504.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11504
end
end

/- ENReplay.Coefficients.DegreeSource11520 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11520

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11520.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11520
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11536

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11536.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11536
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11552

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11552.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11552
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11568

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11568.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11568
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11584

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11584.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11584
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11600

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11600.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11600
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11616

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11616.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11616
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11632

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11632.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11632
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11648

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11648.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11648
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11664

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11664.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11664
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11680

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11680.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11680
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11696

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11696.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11696
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11712

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11712.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11712
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11728

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11728.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11728
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11744

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11744.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11744
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11760

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11760.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11760
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11776

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11776.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11776
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11792

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11792.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11792
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11808

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11808.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11808
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11824

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11824.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11824
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11840

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11840.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11840
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11856

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11856.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11856
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11872

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11872.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11872
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11888

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11888.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11888
end
end

/- ENReplay.Coefficients.DegreeSource11904 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11904

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11904.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11904
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11920

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11920.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11920
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11936

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11936.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11936
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11952

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11952.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11952
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11968

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11968.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11968
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource11984

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows11984.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource11984
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12000

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12000.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12000
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12016

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12016.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12016
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12032

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12032.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12032
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12048

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12048.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12048
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12064

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12064.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12064
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12080

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12080.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12080
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12096

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12096.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12096
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12112

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12112.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12112
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12128

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12128.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12128
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12144

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12144.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12144
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12160

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12160.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12160
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12176

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12176.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12176
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12192

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12192.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12192
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12208

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12208.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12208
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12224

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12224.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12224
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12240

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12240.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12240
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12256

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12256.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12256
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource12272

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows12272.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource12272
end
end
