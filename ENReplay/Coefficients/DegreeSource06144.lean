module
public import ENReplay.Numeric.DegreeEvidence.Inputs0Part000
public import ENReplay.Numeric.DegreeEvidence.Inputs0Part001
meta import ENReplay.KernelRfl
public import ENReplay.RunCollect
meta import ENReplay.ReplayLiteral
public import EN.Certificate.ReplayStagedMerge
public import ENReplay.Batches.Degree.B0096
public import ENReplay.Batches.Degree.B0100
public import ENReplay.Batches.Degree.B0104
public import ENReplay.Batches.Degree.B0108
public import ENReplay.Batches.Degree.B0112
public import ENReplay.Batches.Degree.B0116

@[expose] public section

/- ENReplay.Coefficients.DegreeSource06144 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06144

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06144.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06144
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06160

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06160.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06160
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06176

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06176.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06176
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06192

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06192.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06192
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06208

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06208.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06208
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06224

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06224.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06224
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06240

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06240.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06240
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06256

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06256.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06256
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06272

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06272.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06272
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06288

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06288.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06288
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06304

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06304.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06304
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06320

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06320.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06320
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06336

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06336.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06336
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06352

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06352.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06352
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06368

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06368.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06368
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06384

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06384.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06384
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06400

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06400.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06400
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06416

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06416.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06416
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06432

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06432.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06432
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06448

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06448.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06448
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06464

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06464.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06464
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06480

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06480.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06480
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06496

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06496.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06496
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06512

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06512.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06512
end
end

/- ENReplay.Coefficients.DegreeSource06528 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06528

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06528.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06528
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06544

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06544.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06544
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06560

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06560.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06560
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06576

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06576.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06576
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06592

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06592.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06592
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06608

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06608.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06608
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06624

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06624.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06624
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06640

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06640.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06640
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06656

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06656.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06656
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06672

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06672.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06672
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06688

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06688.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06688
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06704

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06704.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06704
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06720

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06720.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06720
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06736

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06736.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06736
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06752

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06752.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06752
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06768

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06768.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06768
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06784

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06784.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06784
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06800

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06800.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06800
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06816

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06816.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06816
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06832

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06832.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06832
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06848

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06848.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06848
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06864

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06864.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06864
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06880

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06880.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06880
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06896

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06896.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06896
end
end

/- ENReplay.Coefficients.DegreeSource06912 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06912

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06912.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06912
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06928

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06928.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06928
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06944

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06944.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06944
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06960

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06960.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06960
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06976

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06976.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06976
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource06992

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows06992.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource06992
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07008

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07008.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07008
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07024

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07024.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07024
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07040

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07040.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07040
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07056

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07056.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07056
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07072

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07072.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07072
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07088

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07088.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07088
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07104

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07104.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07104
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07120

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07120.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07120
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07136

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07136.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07136
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07152

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07152.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07152
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07168

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07168.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07168
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07184

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07184.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07184
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07200

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07200.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07200
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07216

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07216.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07216
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07232

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07232.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07232
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07248

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07248.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07248
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07264

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07264.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07264
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07280

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07280.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07280
end
end

/- ENReplay.Coefficients.DegreeSource07296 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07296

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07296.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07296
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07312

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07312.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07312
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07328

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07328.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07328
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07344

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07344.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07344
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07360

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07360.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07360
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07376

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07376.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07376
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07392

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07392.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07392
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07408

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07408.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07408
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07424

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07424.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07424
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07440

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07440.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07440
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07456

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07456.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07456
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07472

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07472.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07472
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07488

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07488.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07488
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07504

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07504.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07504
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07520

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07520.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07520
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07536

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07536.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07536
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07552

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07552.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07552
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07568

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07568.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07568
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07584

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07584.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07584
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07600

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07600.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07600
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07616

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07616.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07616
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07632

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07632.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07632
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07648

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07648.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07648
end

section
namespace EN.Certificate.ReplayResidualRows.DegreeSource07664

set_option maxRecDepth 150000
set_option maxHeartbeats 80000000

noncomputable def source : ReplayTerms := (EN.Certificate.ReplayDegreeRows.Rows07664.rows.map degreeReplayTerms).flatMap (fun (q, l) => scaleReplayTerms q l)

theorem rowsMatch : RunCollect.DirectFold.collect RunCollect.DirectFold.before source = rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.DirectFold.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.DirectFold.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.DegreeSource07664
end
end
