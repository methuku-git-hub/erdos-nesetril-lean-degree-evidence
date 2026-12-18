module
public import ENReplay.Numeric.DegreeEvidence.Inputs0Part002
meta import ENReplay.KernelRfl
public import ENReplay.RunCollect
meta import ENReplay.ReplayLiteral
public import EN.Certificate.ReplayStagedMerge
public import ENReplay.Batches.Degree.B0264
public import ENReplay.Batches.Degree.B0268
public import ENReplay.Batches.Degree.B0272
public import ENReplay.Batches.Degree.B0276
public import ENReplay.Batches.Degree.B0280
public import ENReplay.Batches.Degree.B0284

@[expose] public section

/- ENReplay.Coefficients.DegreeSource16896 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource16896

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows16896.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource16896
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource16912

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows16912.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource16912
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource16928

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows16928.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource16928
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource16944

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows16944.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource16944
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource16960

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows16960.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource16960
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource16976

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows16976.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource16976
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource16992

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows16992.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource16992
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17008

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17008.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17008
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17024

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17024.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17024
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17040

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17040.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17040
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17056

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17056.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17056
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17072

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17072.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17072
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17088

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17088.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17088
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17104

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17104.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17104
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17120

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17120.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17120
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17136

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17136.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17136
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17152

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17152.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17152
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17168

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17168.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17168
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17184

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17184.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17184
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17200

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17200.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17200
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17216

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17216.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17216
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17232

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17232.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17232
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17248

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17248.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17248
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17264

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17264.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17264
end
end

/- ENReplay.Coefficients.DegreeSource17280 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17280

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17280.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17280
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17296

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17296.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17296
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17312

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17312.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17312
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17328

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17328.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17328
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17344

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17344.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17344
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17360

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17360.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17360
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17376

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17376.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17376
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17392

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17392.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17392
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17408

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17408.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17408
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17424

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17424.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17424
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17440

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17440.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17440
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17456

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17456.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17456
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17472

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17472.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17472
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17488

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17488.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17488
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17504

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17504.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17504
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17520

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17520.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17520
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17536

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17536.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17536
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17552

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17552.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17552
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17568

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17568.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17568
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17584

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17584.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17584
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17600

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17600.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17600
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17616

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17616.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17616
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17632

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17632.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17632
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17648

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17648.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17648
end
end

/- ENReplay.Coefficients.DegreeSource17664 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17664

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17664.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17664
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17680

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17680.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17680
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17696

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17696.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17696
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17712

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17712.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17712
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17728

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17728.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17728
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17744

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17744.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17744
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17760

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17760.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17760
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17776

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17776.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17776
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17792

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17792.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17792
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17808

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17808.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17808
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17824

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17824.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17824
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17840

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17840.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17840
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17856

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17856.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17856
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17872

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17872.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17872
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17888

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17888.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17888
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17904

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17904.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17904
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17920

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17920.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17920
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17936

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17936.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17936
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17952

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17952.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17952
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17968

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17968.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17968
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource17984

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows17984.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource17984
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource18000

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows18000.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource18000
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource18016

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows18016.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource18016
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource18032

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows18032.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource18032
end
end

/- ENReplay.Coefficients.DegreeSource18048 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource18048

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows18048.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource18048
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource18064

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows18064.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource18064
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource18080

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows18080.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource18080
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource18096

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows18096.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource18096
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource18112

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows18112.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource18112
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource18128

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows18128.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource18128
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource18144

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows18144.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource18144
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource18160

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows18160.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource18160
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource18176

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows18176.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource18176
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource18192

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows18192.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource18192
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource18208

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows18208.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource18208
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource18224

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows18224.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource18224
end
end
