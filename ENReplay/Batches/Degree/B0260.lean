module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows16512
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P026
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P057
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import ENReplay.Keys.P076
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654
public import ENReplay.Keys.P043
public import ENReplay.Keys.P054
public import ENReplay.Keys.P058
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows16640

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14431 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-474865) 33554432, degreeTerms% "14431 1;14433 -1;30856 -1;32003 -1;32023 -1;34657 -1;39811 -1;40280 -1;40317 -1;40873 -1;39816 -1;40292 -1;40324 -1;40883 -1;44580 -1;44728 -1;44749 -1;44783 -1;44502 -1;46053 -1;46077 -1;46173 -1;46867 -1;46986 -1;47017 -1;47125 -1;46873 -1;46998 -1;47025 -1;47137 -1;47171 -1;47205 -1;47217 -1;47237 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14433 B16512.228;30856 B16512.229;32003 B16512.235;32023 B16512.225;34657 B16512.171;39811 B16512.201;40280 B16512.172;40317 B16512.202;40873 B16512.173;39816 B16512.230;40292 B16512.178;40324 B16512.227;40883 B16512.179;44580 B16512.205;44728 B16512.180;44749 B16512.206;44783 B16512.181;44502 B16512.218;46053 B16512.236;46077 B16512.219;46173 B16512.187;46867 B16512.209;46986 B16512.188;47017 B16512.210;47125 B16512.189;46873 B16512.222;46998 B16512.194;47025 B16512.223;47137 B16512.195;47171 B16512.213;47205 B16512.196;47217 B16512.214;47237 B16512.197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14431 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-311619) 67108864, degreeTerms% "14431 1;14432 -1;43662 -1;44108 -1;44137 -1;45090 -1;44476 -1;46041 -1;46072 -1;46163 -1;44502 -2;46053 -2;46077 -2;46173 -2;46867 -2;46986 -2;47017 -2;47125 -2;46873 -1;46998 -1;47025 -1;47137 -1;47171 -1;47205 -1;47217 -1;47237 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14432 B16512.215;43662 B16512.216;44108 B16512.182;44137 B16512.217;45090 B16512.183;44476 B16512.207;46041 B16512.234;46072 B16512.208;46163 B16512.185;44502 B16512.218;46053 B16512.236;46077 B16512.219;46173 B16512.187;46867 B16512.209;46986 B16512.188;47017 B16512.210;47125 B16512.189;44502 B16512.220;46053 B16512.238;46077 B16512.221;46173 B16512.191;46867 B16512.211;46986 B16512.192;47017 B16512.212;47125 B16512.193;46873 B16512.222;46998 B16512.194;47025 B16512.223;47137 B16512.195;47171 B16512.213;47205 B16512.196;47217 B16512.214;47237 B16512.197"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14437 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-47623) 2097152, degreeTerms% "14437 1;14441 -1;23459 -1;24120 -1;31995 -1;34647 -1;32005 -2;34658 -2;40281 -2;40874 -2;40294 -1;40884 -1;44729 -1;44784 -1;44126 -1;45099 -1;46045 -1;46164 -1;46065 -2;46174 -2;46987 -2;47126 -2;47000 -1;47138 -1;47206 -1;47238 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14441 B16512.165;23459 B16512.166;24120 B16512.167;31995 B16512.233;34647 B16512.169;32005 B16512.170;34658 B16512.171;40281 B16512.172;40874 B16512.173;32005 B16512.174;34658 B16512.175;40281 B16512.176;40874 B16512.177;40294 B16512.178;40884 B16512.179;44729 B16512.180;44784 B16512.181;44126 B16512.182;45099 B16512.183;46045 B16512.234;46164 B16512.185;46065 B16512.186;46174 B16512.187;46987 B16512.188;47126 B16512.189;46065 B16512.190;46174 B16512.191;46987 B16512.192;47126 B16512.193;47000 B16512.194;47138 B16512.195;47206 B16512.196;47238 B16512.197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-47623) 2097152, degreeTerms% "14437 1;14441 -1;23459 -1;24120 -1;31995 -1;34647 -1;32005 -2;34658 -2;40281 -2;40874 -2;40294 -1;40884 -1;44729 -1;44784 -1;44126 -1;45099 -1;46045 -1;46164 -1;46065 -2;46174 -2;46987 -2;47126 -2;47000 -1;47138 -1;47206 -1;47238 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14437 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-960875) 33554432, degreeTerms% "14437 1;14440 -1;30828 -1;31995 -2;34647 -1;39809 -2;40281 -4;40874 -2;44581 -1;44729 -2;44784 -1;44473 -1;46045 -2;46164 -1;46865 -2;46987 -4;47126 -2;47172 -1;47206 -2;47238 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14440 B16512.215;30828 B16512.199;31995 B16512.233;31995 B16512.239;34647 B16512.169;39809 B16512.240;40281 B16512.172;40281 B16512.202;40874 B16512.173;39809 B16512.241;40281 B16512.176;40281 B16512.204;40874 B16512.177;44581 B16512.205;44729 B16512.180;44729 B16512.206;44784 B16512.181;44473 B16512.207;46045 B16512.234;46045 B16512.242;46164 B16512.185;46865 B16512.243;46987 B16512.188;46987 B16512.210;47126 B16512.189;46865 B16512.244;46987 B16512.192;46987 B16512.212;47126 B16512.193;47172 B16512.213;47206 B16512.196;47206 B16512.214;47238 B16512.197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14437 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-131693) 8388608, degreeTerms% "14437 1;14439 -1;30857 -1;32005 -2;34658 -1;39809 -1;40281 -2;40874 -1;39817 -1;40294 -2;40884 -1;44581 -1;44729 -2;44784 -1;44514 -1;46065 -2;46174 -1;46865 -1;46987 -2;47126 -1;46874 -1;47000 -2;47138 -1;47172 -1;47206 -2;47238 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14439 B16512.228;30857 B16512.229;32005 B16512.170;32005 B16512.225;34658 B16512.171;39809 B16512.240;40281 B16512.172;40281 B16512.202;40874 B16512.173;39817 B16512.230;40294 B16512.178;40294 B16512.227;40884 B16512.179;44581 B16512.205;44729 B16512.180;44729 B16512.206;44784 B16512.181;44514 B16512.218;46065 B16512.186;46065 B16512.219;46174 B16512.187;46865 B16512.243;46987 B16512.188;46987 B16512.210;47126 B16512.189;46874 B16512.222;47000 B16512.194;47000 B16512.223;47138 B16512.195;47172 B16512.213;47206 B16512.196;47206 B16512.214;47238 B16512.197"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-131693) 8388608, degreeTerms% "14437 1;14439 -1;30857 -1;32005 -2;34658 -1;39809 -1;40281 -2;40874 -1;39817 -1;40294 -2;40884 -1;44581 -1;44729 -2;44784 -1;44514 -1;46065 -2;46174 -1;46865 -1;46987 -2;47126 -1;46874 -1;47000 -2;47138 -1;47172 -1;47206 -2;47238 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14437 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3024507) 67108864, degreeTerms% "14437 1;14438 -1;43674 -1;44126 -2;45099 -1;44473 -1;46045 -2;46164 -1;44514 -2;46065 -4;46174 -2;46865 -2;46987 -4;47126 -2;46874 -1;47000 -2;47138 -1;47172 -1;47206 -2;47238 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14438 B16512.215;43674 B16512.216;44126 B16512.182;44126 B16512.217;45099 B16512.183;44473 B16512.207;46045 B16512.234;46045 B16512.242;46164 B16512.185;44514 B16512.218;46065 B16512.186;46065 B16512.219;46174 B16512.187;46865 B16512.243;46987 B16512.188;46987 B16512.210;47126 B16512.189;44514 B16512.220;46065 B16512.190;46065 B16512.221;46174 B16512.191;46865 B16512.244;46987 B16512.192;46987 B16512.212;47126 B16512.193;46874 B16512.222;47000 B16512.194;47000 B16512.223;47138 B16512.195;47172 B16512.213;47206 B16512.196;47206 B16512.214;47238 B16512.197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14442 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-311521) 33554432, degreeTerms% "14442 1;14446 -1;23460 -1;24121 -1;31998 -1;34648 -2;32004 -1;40282 -1;40875 -1;32006 -1;34659 -1;40283 -1;40876 -2;40293 -1;44730 -1;44785 -1;44127 -1;45100 -1;46050 -1;46165 -2;46064 -1;46988 -1;47127 -1;46066 -1;46175 -1;46989 -1;47128 -2;46999 -1;47207 -1;47239 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14446 B16512.245;23460 B16512.166;24121 B16512.167;31998 B16512.233;34648 B16512.169;32004 B16512.170;34648 B16512.246;40282 B16512.172;40875 B16512.173;32006 B16512.174;34659 B16512.175;40283 B16512.176;40876 B16512.177;40293 B16512.178;40876 B16512.247;44730 B16512.180;44785 B16512.181;44127 B16512.182;45100 B16512.183;46050 B16512.234;46165 B16512.185;46064 B16512.186;46165 B16512.248;46988 B16512.188;47127 B16512.189;46066 B16512.190;46175 B16512.191;46989 B16512.192;47128 B16512.193;46999 B16512.194;47128 B16512.249;47207 B16512.196;47239 B16512.197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14442 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-311521) 33554432, degreeTerms% "14442 1;14446 -1;23460 -1;24121 -1;32004 -1;34648 -2;31998 -1;40282 -1;40875 -1;32006 -1;34659 -1;40293 -1;40876 -2;40283 -1;44730 -1;44785 -1;44127 -1;45100 -1;46064 -1;46165 -2;46050 -1;46988 -1;47127 -1;46066 -1;46175 -1;46999 -1;47128 -2;46989 -1;47207 -1;47239 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14446 B16512.245;23460 B16512.166;24121 B16512.167;31998 B16512.233;34648 B16512.169;32004 B16512.170;34648 B16512.246;40282 B16512.172;40875 B16512.173;32006 B16512.174;34659 B16512.175;40283 B16512.176;40876 B16512.177;40293 B16512.178;40876 B16512.247;44730 B16512.180;44785 B16512.181;44127 B16512.182;45100 B16512.183;46050 B16512.234;46165 B16512.185;46064 B16512.186;46165 B16512.248;46988 B16512.188;47127 B16512.189;46066 B16512.190;46175 B16512.191;46989 B16512.192;47128 B16512.193;46999 B16512.194;47128 B16512.249;47207 B16512.196;47239 B16512.197"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14442 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-617027) 33554432, degreeTerms% "14442 1;14445 -1;30834 -1;31998 -1;32004 -1;34648 -1;39812 -1;40282 -2;40875 -1;39813 -1;40283 -1;40293 -1;40876 -1;44582 -1;44730 -2;44785 -1;44481 -1;46050 -1;46064 -1;46165 -1;46868 -1;46988 -2;47127 -1;46869 -1;46989 -1;46999 -1;47128 -1;47173 -1;47207 -2;47239 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14445 B16512.245;30834 B16512.199;31998 B16512.233;32004 B16512.200;34648 B16512.169;39812 B16512.201;40282 B16512.172;40282 B16512.250;40875 B16512.173;39813 B16512.203;40283 B16512.176;40293 B16512.204;40876 B16512.177;44582 B16512.205;44730 B16512.180;44730 B16512.251;44785 B16512.181;44481 B16512.207;46050 B16512.234;46064 B16512.208;46165 B16512.185;46868 B16512.209;46988 B16512.188;46988 B16512.252;47127 B16512.189;46869 B16512.211;46989 B16512.192;46999 B16512.212;47128 B16512.193;47173 B16512.213;47207 B16512.196;47207 B16512.253;47239 B16512.197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14442 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-617027) 33554432, degreeTerms% "14442 1;14445 -1;30834 -1;32004 -1;31998 -1;34648 -1;39812 -1;40282 -2;40875 -1;39813 -1;40293 -1;40283 -1;40876 -1;44582 -1;44730 -2;44785 -1;44481 -1;46064 -1;46050 -1;46165 -1;46868 -1;46988 -2;47127 -1;46869 -1;46999 -1;46989 -1;47128 -1;47173 -1;47207 -2;47239 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14445 B16512.245;30834 B16512.199;31998 B16512.233;32004 B16512.200;34648 B16512.169;39812 B16512.201;40282 B16512.172;40282 B16512.250;40875 B16512.173;39813 B16512.203;40283 B16512.176;40293 B16512.204;40876 B16512.177;44582 B16512.205;44730 B16512.180;44730 B16512.251;44785 B16512.181;44481 B16512.207;46050 B16512.234;46064 B16512.208;46165 B16512.185;46868 B16512.209;46988 B16512.188;46988 B16512.252;47127 B16512.189;46869 B16512.211;46989 B16512.192;46999 B16512.212;47128 B16512.193;47173 B16512.213;47207 B16512.196;47207 B16512.253;47239 B16512.197"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14442 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-415381) 67108864, degreeTerms% "14442 1;14444 -1;30858 -1;32006 -2;34659 -1;39813 -2;40283 -2;40293 -2;40876 -2;44582 -1;44730 -2;44785 -1;44515 -1;46066 -2;46175 -1;46869 -2;46989 -2;46999 -2;47128 -2;47173 -1;47207 -2;47239 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14444 B16512.215;30858 B16512.232;32006 B16512.174;32006 B16512.254;34659 B16512.175;39813 B16512.203;40283 B16512.176;40293 B16512.204;40876 B16512.177;39813 B16512.255;40293 B16512.178;40283 B16512.227;40876 B16512.247;44582 B16512.205;44730 B16512.180;44730 B16512.251;44785 B16512.181;44515 B16512.220;46066 B16512.190;46066 B16512.256;46175 B16512.191;46869 B16512.211;46989 B16512.192;46999 B16512.212;47128 B16512.193;46869 B16512.257;46999 B16512.194;46989 B16512.223;47128 B16512.249;47173 B16512.213;47207 B16512.196;47207 B16512.253;47239 B16512.197"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14442 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-705767) 33554432, degreeTerms% "14442 1;14443 -1;43675 -1;44127 -2;45100 -1;44481 -2;46050 -2;46064 -2;46165 -2;46868 -1;46988 -2;47127 -1;44515 -1;46066 -2;46175 -1;46869 -2;46989 -2;46999 -2;47128 -2;47173 -1;47207 -2;47239 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14443 B16512.215;43675 B16512.216;44127 B16512.182;44127 B16512.258;45100 B16512.183;44481 B16512.207;46050 B16512.234;46064 B16512.208;46165 B16512.185;44481 B16512.259;46064 B16512.186;46050 B16512.260;46165 B16512.248;46868 B16512.209;46988 B16512.188;46988 B16512.252;47127 B16512.189;44515 B16512.220;46066 B16512.190;46066 B16512.256;46175 B16512.191;46869 B16512.211;46989 B16512.192;46999 B16512.212;47128 B16512.193;46869 B16512.257;46999 B16512.194;46989 B16512.223;47128 B16512.249;47173 B16512.213;47207 B16512.196;47207 B16512.253;47239 B16512.197"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14447 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-615231) 33554432, degreeTerms% "14447 1;14452 -1;23461 -1;24122 -1;31999 -1;34650 -1;32007 -2;34661 -2;40284 -2;40877 -2;40295 -1;40886 -1;44731 -1;44786 -1;44124 -1;45093 -1;46048 -1;46166 -1;46067 -2;46176 -2;46990 -2;47129 -2;47001 -1;47139 -1;47208 -1;47240 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14452 B16512.215;23461 B16512.166;24122 B16512.167;31999 B16512.233;34650 B16512.169;32007 B16512.170;34661 B16512.171;40284 B16512.172;40877 B16512.173;32007 B16512.174;34661 B16512.175;40284 B16512.176;40877 B16512.177;40295 B16512.178;40886 B16512.179;44731 B16512.180;44786 B16512.181;44124 B16512.182;45093 B16512.261;46048 B16512.234;46166 B16512.185;46067 B16512.186;46176 B16512.187;46990 B16512.188;47129 B16512.189;46067 B16512.190;46176 B16512.191;46990 B16512.192;47129 B16512.193;47001 B16512.194;47139 B16512.195;47208 B16512.196;47240 B16512.197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14447 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-931723) 67108864, degreeTerms% "14447 1;14451 -1;23466 -1;24122 -1;32011 -1;34650 -1;32014 -2;34661 -2;40308 -2;40877 -2;40309 -1;40886 -1;44743 -1;44786 -1;44112 -1;45093 -1;46055 -1;46166 -1;46060 -2;46176 -2;47007 -2;47129 -2;47008 -1;47139 -1;47212 -1;47240 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14451 B16512.215;23466 B16512.224;24122 B16512.167;32011 B16512.239;34650 B16512.169;32014 B16512.262;34661 B16512.171;40308 B16512.202;40877 B16512.173;32014 B16512.263;34661 B16512.175;40308 B16512.204;40877 B16512.177;40309 B16512.227;40886 B16512.179;44743 B16512.206;44786 B16512.181;44112 B16512.217;45093 B16512.261;46055 B16512.242;46166 B16512.185;46060 B16512.260;46176 B16512.187;47007 B16512.210;47129 B16512.189;46060 B16512.264;46176 B16512.191;47007 B16512.212;47129 B16512.193;47008 B16512.223;47139 B16512.195;47212 B16512.214;47240 B16512.197"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows16640
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16656

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14447 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-337117) 67108864, degreeTerms% "14447 1;14450 -1;30835 -1;31999 -1;32011 -1;34650 -1;39814 -2;40284 -2;40308 -2;40877 -2;44583 -1;44731 -1;44743 -1;44786 -1;44477 -1;46048 -1;46055 -1;46166 -1;46870 -2;46990 -2;47007 -2;47129 -2;47174 -1;47208 -1;47212 -1;47240 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14450 B16512.215;30835 B16512.199;31999 B16512.233;32011 B16512.239;34650 B16512.169;39814 B16512.201;40284 B16512.172;40308 B16512.202;40877 B16512.173;39814 B16512.203;40284 B16512.176;40308 B16512.204;40877 B16512.177;44583 B16512.205;44731 B16512.180;44743 B16512.206;44786 B16512.181;44477 B16512.207;46048 B16512.234;46055 B16512.242;46166 B16512.185;46870 B16512.209;46990 B16512.188;47007 B16512.210;47129 B16512.189;46870 B16512.211;46990 B16512.192;47007 B16512.212;47129 B16512.193;47174 B16512.213;47208 B16512.196;47212 B16512.214;47240 B16512.197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14447 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1086679) 67108864, degreeTerms% "14447 1;14449 -1;30859 -1;32007 -1;32014 -1;34661 -1;39814 -1;40284 -1;40308 -1;40877 -1;39818 -1;40295 -1;40309 -1;40886 -1;44583 -1;44731 -1;44743 -1;44786 -1;44503 -1;46067 -1;46060 -1;46176 -1;46870 -1;46990 -1;47007 -1;47129 -1;46875 -1;47001 -1;47008 -1;47139 -1;47174 -1;47208 -1;47212 -1;47240 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14449 B16512.228;30859 B16512.229;32007 B16512.170;32014 B16512.262;34661 B16512.171;39814 B16512.201;40284 B16512.172;40308 B16512.202;40877 B16512.173;39818 B16512.230;40295 B16512.178;40309 B16512.227;40886 B16512.179;44583 B16512.205;44731 B16512.180;44743 B16512.206;44786 B16512.181;44503 B16512.259;46067 B16512.186;46060 B16512.260;46176 B16512.187;46870 B16512.209;46990 B16512.188;47007 B16512.210;47129 B16512.189;46875 B16512.222;47001 B16512.194;47008 B16512.223;47139 B16512.195;47174 B16512.213;47208 B16512.196;47212 B16512.214;47240 B16512.197"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1086679) 67108864, degreeTerms% "14447 1;14449 -1;30859 -1;32007 -1;32014 -1;34661 -1;39814 -1;40284 -1;40308 -1;40877 -1;39818 -1;40295 -1;40309 -1;40886 -1;44583 -1;44731 -1;44743 -1;44786 -1;44503 -1;46067 -1;46060 -1;46176 -1;46870 -1;46990 -1;47007 -1;47129 -1;46875 -1;47001 -1;47008 -1;47139 -1;47174 -1;47208 -1;47212 -1;47240 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14447 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-396313) 33554432, degreeTerms% "14447 1;14448 -1;43663 -1;44124 -1;44112 -1;45093 -1;44477 -1;46048 -1;46055 -1;46166 -1;44503 -2;46067 -2;46060 -2;46176 -2;46870 -2;46990 -2;47007 -2;47129 -2;46875 -1;47001 -1;47008 -1;47139 -1;47174 -1;47208 -1;47212 -1;47240 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14448 B16512.215;43663 B16512.265;44124 B16512.182;44112 B16512.217;45093 B16512.261;44477 B16512.207;46048 B16512.234;46055 B16512.242;46166 B16512.185;44503 B16512.259;46067 B16512.186;46060 B16512.260;46176 B16512.187;46870 B16512.209;46990 B16512.188;47007 B16512.210;47129 B16512.189;44503 B16512.266;46067 B16512.190;46060 B16512.264;46176 B16512.191;46870 B16512.211;46990 B16512.192;47007 B16512.212;47129 B16512.193;46875 B16512.222;47001 B16512.194;47008 B16512.223;47139 B16512.195;47174 B16512.213;47208 B16512.196;47212 B16512.214;47240 B16512.197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14453 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-468789) 16777216, degreeTerms% "14453 1;14459 -1;23462 -1;24123 -1;31996 -1;34651 -1;32005 -1;34662 -1;40285 -1;40878 -1;32008 -1;34665 -1;40286 -1;40879 -1;40297 -1;40888 -1;44732 -1;44787 -1;44128 -1;45102 -1;46046 -1;46169 -1;46065 -1;46179 -1;46994 -1;47133 -1;46069 -1;46181 -1;46995 -1;47134 -1;47005 -1;47143 -1;47209 -1;47241 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14459 B16512.215;23462 B16512.166;24123 B16512.167;31996 B16512.233;34651 B16512.169;32005 B16512.235;34662 B16512.171;40285 B16512.172;40878 B16512.173;32008 B16512.174;34665 B16512.175;40286 B16512.176;40879 B16512.177;40297 B16512.178;40888 B16512.179;44732 B16512.180;44787 B16512.181;44128 B16512.182;45102 B16512.183;46046 B16512.234;46169 B16512.185;46065 B16512.236;46179 B16512.187;46994 B16512.188;47133 B16512.189;46069 B16512.190;46181 B16512.191;46995 B16512.192;47134 B16512.193;47005 B16512.194;47143 B16512.195;47209 B16512.196;47241 B16512.197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14453 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1598443) 67108864, degreeTerms% "14453 1;14458 -1;23476 -1;24123 -1;32018 -1;34651 -1;32024 -1;34662 -1;40318 -1;40878 -1;32027 -1;34665 -1;40319 -1;40879 -1;40326 -1;40888 -1;44750 -1;44787 -1;44144 -1;45102 -1;46071 -1;46169 -1;46080 -1;46179 -1;47021 -1;47133 -1;46082 -1;46181 -1;47022 -1;47134 -1;47029 -1;47143 -1;47221 -1;47241 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14458 B16512.215;23476 B16512.224;24123 B16512.167;32018 B16512.239;34651 B16512.169;32024 B16512.225;34662 B16512.171;40318 B16512.202;40878 B16512.173;32027 B16512.226;34665 B16512.175;40319 B16512.204;40879 B16512.177;40326 B16512.227;40888 B16512.179;44750 B16512.206;44787 B16512.181;44144 B16512.217;45102 B16512.183;46071 B16512.242;46169 B16512.185;46080 B16512.219;46179 B16512.187;47021 B16512.210;47133 B16512.189;46082 B16512.221;46181 B16512.191;47022 B16512.212;47134 B16512.193;47029 B16512.223;47143 B16512.195;47221 B16512.214;47241 B16512.197"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14453 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1717305) 67108864, degreeTerms% "14453 1;14457 -1;30829 -1;31996 -1;32018 -1;34651 -1;39802 -1;40285 -1;40318 -1;40878 -1;39810 -1;40286 -1;40319 -1;40879 -1;44584 -1;44732 -1;44750 -1;44787 -1;44474 -1;46046 -1;46071 -1;46169 -1;46857 -1;46994 -1;47021 -1;47133 -1;46866 -1;46995 -1;47022 -1;47134 -1;47178 -1;47209 -1;47221 -1;47241 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14457 B16512.215;30829 B16512.199;31996 B16512.233;32018 B16512.239;34651 B16512.169;39802 B16512.240;40285 B16512.172;40318 B16512.202;40878 B16512.173;39810 B16512.241;40286 B16512.176;40319 B16512.204;40879 B16512.177;44584 B16512.205;44732 B16512.180;44750 B16512.206;44787 B16512.181;44474 B16512.207;46046 B16512.234;46071 B16512.242;46169 B16512.185;46857 B16512.243;46994 B16512.188;47021 B16512.210;47133 B16512.189;46866 B16512.244;46995 B16512.192;47022 B16512.212;47134 B16512.193;47178 B16512.213;47209 B16512.196;47221 B16512.214;47241 B16512.197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14453 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2066791) 67108864, degreeTerms% "14453 1;14456 -1;30841 -1;32005 -1;32024 -1;34662 -1;39802 -1;40285 -1;40318 -1;40878 -1;39819 -1;40297 -1;40326 -1;40888 -1;44584 -1;44732 -1;44750 -1;44787 -1;44489 -1;46065 -1;46080 -1;46179 -1;46857 -1;46994 -1;47021 -1;47133 -1;46878 -1;47005 -1;47029 -1;47143 -1;47178 -1;47209 -1;47221 -1;47241 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14456 B16512.215;30841 B16512.229;32005 B16512.235;32024 B16512.225;34662 B16512.171;39802 B16512.240;40285 B16512.172;40318 B16512.202;40878 B16512.173;39819 B16512.230;40297 B16512.178;40326 B16512.227;40888 B16512.179;44584 B16512.205;44732 B16512.180;44750 B16512.206;44787 B16512.181;44489 B16512.218;46065 B16512.236;46080 B16512.219;46179 B16512.187;46857 B16512.243;46994 B16512.188;47021 B16512.210;47133 B16512.189;46878 B16512.222;47005 B16512.194;47029 B16512.223;47143 B16512.195;47178 B16512.213;47209 B16512.196;47221 B16512.214;47241 B16512.197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14453 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2252373) 67108864, degreeTerms% "14453 1;14455 -1;30860 -1;32008 -1;32027 -1;34665 -1;39810 -1;40286 -1;40319 -1;40879 -1;39819 -1;40297 -1;40326 -1;40888 -1;44584 -1;44732 -1;44750 -1;44787 -1;44516 -1;46069 -1;46082 -1;46181 -1;46866 -1;46995 -1;47022 -1;47134 -1;46878 -1;47005 -1;47029 -1;47143 -1;47178 -1;47209 -1;47221 -1;47241 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14455 B16512.215;30860 B16512.232;32008 B16512.174;32027 B16512.226;34665 B16512.175;39810 B16512.241;40286 B16512.176;40319 B16512.204;40879 B16512.177;39819 B16512.230;40297 B16512.178;40326 B16512.227;40888 B16512.179;44584 B16512.205;44732 B16512.180;44750 B16512.206;44787 B16512.181;44516 B16512.220;46069 B16512.190;46082 B16512.221;46181 B16512.191;46866 B16512.244;46995 B16512.192;47022 B16512.212;47134 B16512.193;46878 B16512.222;47005 B16512.194;47029 B16512.223;47143 B16512.195;47178 B16512.213;47209 B16512.196;47221 B16512.214;47241 B16512.197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14453 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1188245) 33554432, degreeTerms% "14453 1;14454 -1;43676 -1;44128 -1;44144 -1;45102 -1;44474 -1;46046 -1;46071 -1;46169 -1;44489 -1;46065 -1;46080 -1;46179 -1;46857 -1;46994 -1;47021 -1;47133 -1;44516 -1;46069 -1;46082 -1;46181 -1;46866 -1;46995 -1;47022 -1;47134 -1;46878 -1;47005 -1;47029 -1;47143 -1;47178 -1;47209 -1;47221 -1;47241 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14454 B16512.215;43676 B16512.216;44128 B16512.182;44144 B16512.217;45102 B16512.183;44474 B16512.207;46046 B16512.234;46071 B16512.242;46169 B16512.185;44489 B16512.218;46065 B16512.236;46080 B16512.219;46179 B16512.187;46857 B16512.243;46994 B16512.188;47021 B16512.210;47133 B16512.189;44516 B16512.220;46069 B16512.190;46082 B16512.221;46181 B16512.191;46866 B16512.244;46995 B16512.192;47022 B16512.212;47134 B16512.193;46878 B16512.222;47005 B16512.194;47029 B16512.223;47143 B16512.195;47178 B16512.213;47209 B16512.196;47221 B16512.214;47241 B16512.197"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14460 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-59233) 67108864, degreeTerms% "14460 1;14465 -1;23463 -1;24124 -1;32000 -1;34653 -1;32006 -2;34663 -2;40288 -2;40880 -2;40296 -1;40887 -1;44734 -1;44788 -1;44129 -1;45103 -1;46051 -1;46170 -1;46066 -2;46180 -2;46996 -2;47135 -2;47004 -1;47142 -1;47210 -1;47242 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14465 B16512.215;23463 B16512.166;24124 B16512.167;32000 B16512.233;34653 B16512.169;32006 B16512.235;34663 B16512.171;40288 B16512.172;40880 B16512.173;32006 B16512.237;34663 B16512.175;40288 B16512.176;40880 B16512.177;40296 B16512.178;40887 B16512.179;44734 B16512.180;44788 B16512.181;44129 B16512.182;45103 B16512.183;46051 B16512.234;46170 B16512.185;46066 B16512.236;46180 B16512.187;46996 B16512.188;47135 B16512.189;46066 B16512.238;46180 B16512.191;46996 B16512.192;47135 B16512.193;47004 B16512.194;47142 B16512.195;47210 B16512.196;47242 B16512.197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14460 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-18001) 2097152, degreeTerms% "14460 1;14464 -1;23477 -1;24124 -1;32020 -1;34653 -1;32025 -2;34663 -2;40321 -2;40880 -2;40325 -1;40887 -1;44752 -1;44788 -1;44145 -1;45103 -1;46074 -1;46170 -1;46081 -2;46180 -2;47023 -2;47135 -2;47028 -1;47142 -1;47222 -1;47242 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14464 B16512.215;23477 B16512.224;24124 B16512.167;32020 B16512.200;34653 B16512.169;32025 B16512.225;34663 B16512.171;40321 B16512.202;40880 B16512.173;32025 B16512.226;34663 B16512.175;40321 B16512.204;40880 B16512.177;40325 B16512.227;40887 B16512.179;44752 B16512.206;44788 B16512.181;44145 B16512.217;45103 B16512.183;46074 B16512.208;46170 B16512.185;46081 B16512.219;46180 B16512.187;47023 B16512.210;47135 B16512.189;46081 B16512.221;46180 B16512.191;47023 B16512.212;47135 B16512.193;47028 B16512.223;47142 B16512.195;47222 B16512.214;47242 B16512.197"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14460 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-692115) 67108864, degreeTerms% "14460 1;14463 -1;30836 -1;32000 -1;32020 -1;34653 -1;39813 -2;40288 -2;40321 -2;40880 -2;44586 -1;44734 -1;44752 -1;44788 -1;44482 -1;46051 -1;46074 -1;46170 -1;46869 -2;46996 -2;47023 -2;47135 -2;47179 -1;47210 -1;47222 -1;47242 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14463 B16512.215;30836 B16512.199;32000 B16512.233;32020 B16512.200;34653 B16512.169;39813 B16512.240;40288 B16512.172;40321 B16512.202;40880 B16512.173;39813 B16512.241;40288 B16512.176;40321 B16512.204;40880 B16512.177;44586 B16512.205;44734 B16512.180;44752 B16512.206;44788 B16512.181;44482 B16512.207;46051 B16512.234;46074 B16512.208;46170 B16512.185;46869 B16512.243;46996 B16512.188;47023 B16512.210;47135 B16512.189;46869 B16512.244;46996 B16512.192;47023 B16512.212;47135 B16512.193;47179 B16512.213;47210 B16512.196;47222 B16512.214;47242 B16512.197"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14460 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-75325) 16777216, degreeTerms% "14460 1;14462 -1;30842 -1;32006 -1;32025 -1;34663 -1;39813 -1;40288 -1;40321 -1;40880 -1;39806 -1;40296 -1;40325 -1;40887 -1;44586 -1;44734 -1;44752 -1;44788 -1;44490 -1;46066 -1;46081 -1;46180 -1;46869 -1;46996 -1;47023 -1;47135 -1;46863 -1;47004 -1;47028 -1;47142 -1;47179 -1;47210 -1;47222 -1;47242 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14462 B16512.228;30842 B16512.267;32006 B16512.235;32025 B16512.225;34663 B16512.171;39813 B16512.240;40288 B16512.172;40321 B16512.202;40880 B16512.173;39806 B16512.268;40296 B16512.178;40325 B16512.227;40887 B16512.179;44586 B16512.205;44734 B16512.180;44752 B16512.206;44788 B16512.181;44490 B16512.269;46066 B16512.236;46081 B16512.219;46180 B16512.187;46869 B16512.243;46996 B16512.188;47023 B16512.210;47135 B16512.189;46863 B16512.270;47004 B16512.194;47028 B16512.223;47142 B16512.195;47179 B16512.213;47210 B16512.196;47222 B16512.214;47242 B16512.197"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-75325) 16777216, degreeTerms% "14460 1;14462 -1;30842 -1;32006 -1;32025 -1;34663 -1;39813 -1;40288 -1;40321 -1;40880 -1;39806 -1;40296 -1;40325 -1;40887 -1;44586 -1;44734 -1;44752 -1;44788 -1;44490 -1;46066 -1;46081 -1;46180 -1;46869 -1;46996 -1;47023 -1;47135 -1;46863 -1;47004 -1;47028 -1;47142 -1;47179 -1;47210 -1;47222 -1;47242 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14460 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-49291) 33554432, degreeTerms% "14460 1;14461 -1;43677 -1;44129 -1;44145 -1;45103 -1;44482 -1;46051 -1;46074 -1;46170 -1;44490 -2;46066 -2;46081 -2;46180 -2;46869 -2;46996 -2;47023 -2;47135 -2;46863 -1;47004 -1;47028 -1;47142 -1;47179 -1;47210 -1;47222 -1;47242 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14461 B16512.215;43677 B16512.216;44129 B16512.182;44145 B16512.217;45103 B16512.183;44482 B16512.207;46051 B16512.234;46074 B16512.208;46170 B16512.185;44490 B16512.269;46066 B16512.236;46081 B16512.219;46180 B16512.187;46869 B16512.243;46996 B16512.188;47023 B16512.210;47135 B16512.189;44490 B16512.271;46066 B16512.238;46081 B16512.221;46180 B16512.191;46869 B16512.244;46996 B16512.192;47023 B16512.212;47135 B16512.193;46863 B16512.270;47004 B16512.194;47028 B16512.223;47142 B16512.195;47179 B16512.213;47210 B16512.196;47222 B16512.214;47242 B16512.197"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows16656
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16672

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14466 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-627943) 67108864, degreeTerms% "14466 1;14470 -1;23464 -1;24125 -1;32009 -3;34673 -3;40307 -3;40890 -3;44742 -1;44789 -1;44106 -1;45089 -1;46052 -3;46182 -3;47006 -3;47144 -3;47211 -1;47243 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14470 B16512.215;23464 B16512.166;24125 B16512.167;32009 B16512.233;34673 B16512.169;32009 B16512.235;34673 B16512.171;40307 B16512.172;40890 B16512.173;32009 B16512.237;34673 B16512.175;40307 B16512.176;40890 B16512.177;40307 B16512.178;40890 B16512.179;44742 B16512.180;44789 B16512.181;44106 B16512.182;45089 B16512.183;46052 B16512.234;46182 B16512.185;46052 B16512.236;46182 B16512.187;47006 B16512.188;47144 B16512.189;46052 B16512.238;46182 B16512.191;47006 B16512.192;47144 B16512.193;47006 B16512.194;47144 B16512.195;47211 B16512.196;47243 B16512.197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14466 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-488705) 67108864, degreeTerms% "14466 1;14469 -1;23478 -1;24125 -1;32028 -3;34673 -3;40328 -3;40890 -3;44754 -1;44789 -1;44135 -1;45089 -1;46083 -3;46182 -3;47030 -3;47144 -3;47223 -1;47243 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14469 B16512.215;23478 B16512.224;24125 B16512.167;32028 B16512.200;34673 B16512.169;32028 B16512.225;34673 B16512.171;40328 B16512.202;40890 B16512.173;32028 B16512.226;34673 B16512.175;40328 B16512.204;40890 B16512.177;40328 B16512.227;40890 B16512.179;44754 B16512.206;44789 B16512.181;44135 B16512.217;45089 B16512.183;46083 B16512.208;46182 B16512.185;46083 B16512.219;46182 B16512.187;47030 B16512.210;47144 B16512.189;46083 B16512.221;46182 B16512.191;47030 B16512.212;47144 B16512.193;47030 B16512.223;47144 B16512.195;47223 B16512.214;47243 B16512.197"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14466 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (81067) 33554432, degreeTerms% "14466 1;14468 -1;30861 -1;32009 -1;32028 -1;34673 -1;39821 -2;40307 -2;40328 -2;40890 -2;44588 -1;44742 -1;44754 -1;44789 -1;44498 -1;46052 -1;46083 -1;46182 -1;46879 -2;47006 -2;47030 -2;47144 -2;47180 -1;47211 -1;47223 -1;47243 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14468 B16512.198;30861 B16512.199;32009 B16512.233;32028 B16512.200;34673 B16512.169;39821 B16512.201;40307 B16512.172;40328 B16512.202;40890 B16512.173;39821 B16512.203;40307 B16512.176;40328 B16512.204;40890 B16512.177;44588 B16512.205;44742 B16512.180;44754 B16512.206;44789 B16512.181;44498 B16512.207;46052 B16512.234;46083 B16512.208;46182 B16512.185;46879 B16512.209;47006 B16512.188;47030 B16512.210;47144 B16512.189;46879 B16512.211;47006 B16512.192;47030 B16512.212;47144 B16512.193;47180 B16512.213;47211 B16512.196;47223 B16512.214;47243 B16512.197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (81067) 33554432, degreeTerms% "14466 1;14468 -1;30861 -1;32009 -1;32028 -1;34673 -1;39821 -2;40307 -2;40328 -2;40890 -2;44588 -1;44742 -1;44754 -1;44789 -1;44498 -1;46052 -1;46083 -1;46182 -1;46879 -2;47006 -2;47030 -2;47144 -2;47180 -1;47211 -1;47223 -1;47243 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def row4 : WeightedRow := ⟨mkRat (81067) 33554432, degreeTerms% "14466 1;14468 -1;30861 -1;32009 -1;32028 -1;34673 -1;39821 -2;40307 -2;40328 -2;40890 -2;44588 -1;44742 -1;44754 -1;44789 -1;44498 -1;46052 -1;46083 -1;46182 -1;46879 -2;47006 -2;47030 -2;47144 -2;47180 -1;47211 -1;47223 -1;47243 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14466 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-413005) 67108864, degreeTerms% "14466 1;14467 -1;43658 -1;44106 -1;44135 -1;45089 -1;44498 -3;46052 -3;46083 -3;46182 -3;46879 -3;47006 -3;47030 -3;47144 -3;47180 -1;47211 -1;47223 -1;47243 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14467 B16512.215;43658 B16512.216;44106 B16512.182;44135 B16512.217;45089 B16512.183;44498 B16512.207;46052 B16512.234;46083 B16512.208;46182 B16512.185;44498 B16512.218;46052 B16512.236;46083 B16512.219;46182 B16512.187;46879 B16512.209;47006 B16512.188;47030 B16512.210;47144 B16512.189;44498 B16512.220;46052 B16512.238;46083 B16512.221;46182 B16512.191;46879 B16512.211;47006 B16512.192;47030 B16512.212;47144 B16512.193;46879 B16512.222;47006 B16512.194;47030 B16512.223;47144 B16512.195;47180 B16512.213;47211 B16512.196;47223 B16512.214;47243 B16512.197"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14471 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (93121) 67108864, degreeTerms% "14471 1;14474 -1;23467 -1;24127 -1;32015 -3;34674 -3;40310 -3;40891 -3;44744 -1;44790 -1;44110 -1;45092 -1;46058 -3;46183 -3;47009 -3;47145 -3;47213 -1;47244 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14474 B16512.165;23467 B16512.166;24127 B16512.167;32015 B16512.233;34674 B16512.169;32015 B16512.235;34674 B16512.171;40310 B16512.172;40891 B16512.173;32015 B16512.237;34674 B16512.175;40310 B16512.176;40891 B16512.177;40310 B16512.178;40891 B16512.179;44744 B16512.180;44790 B16512.181;44110 B16512.182;45092 B16512.183;46058 B16512.234;46183 B16512.185;46058 B16512.236;46183 B16512.187;47009 B16512.188;47145 B16512.189;46058 B16512.238;46183 B16512.191;47009 B16512.192;47145 B16512.193;47009 B16512.194;47145 B16512.195;47213 B16512.196;47244 B16512.197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (93121) 67108864, degreeTerms% "14471 1;14474 -1;23467 -1;24127 -1;32015 -3;34674 -3;40310 -3;40891 -3;44744 -1;44790 -1;44110 -1;45092 -1;46058 -3;46183 -3;47009 -3;47145 -3;47213 -1;47244 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14471 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-218829) 33554432, degreeTerms% "14471 1;14473 -1;30862 -1;32015 -2;34674 -1;39822 -2;40310 -4;40891 -2;44589 -1;44744 -2;44790 -1;44499 -1;46058 -2;46183 -1;46880 -2;47009 -4;47145 -2;47181 -1;47213 -2;47244 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14473 B16512.198;30862 B16512.199;32015 B16512.233;32015 B16512.239;34674 B16512.169;39822 B16512.201;40310 B16512.172;40310 B16512.202;40891 B16512.173;39822 B16512.203;40310 B16512.176;40310 B16512.204;40891 B16512.177;44589 B16512.205;44744 B16512.180;44744 B16512.206;44790 B16512.181;44499 B16512.207;46058 B16512.234;46058 B16512.242;46183 B16512.185;46880 B16512.209;47009 B16512.188;47009 B16512.210;47145 B16512.189;46880 B16512.211;47009 B16512.192;47009 B16512.212;47145 B16512.193;47181 B16512.213;47213 B16512.196;47213 B16512.214;47244 B16512.197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-218829) 33554432, degreeTerms% "14471 1;14473 -1;30862 -1;32015 -2;34674 -1;39822 -2;40310 -4;40891 -2;44589 -1;44744 -2;44790 -1;44499 -1;46058 -2;46183 -1;46880 -2;47009 -4;47145 -2;47181 -1;47213 -2;47244 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def row10 : WeightedRow := ⟨mkRat (-218829) 33554432, degreeTerms% "14471 1;14473 -1;30862 -1;32015 -2;34674 -1;39822 -2;40310 -4;40891 -2;44589 -1;44744 -2;44790 -1;44499 -1;46058 -2;46183 -1;46880 -2;47009 -4;47145 -2;47181 -1;47213 -2;47244 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14471 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1697677) 67108864, degreeTerms% "14471 1;14472 -1;43659 -1;44110 -2;45092 -1;44499 -3;46058 -6;46183 -3;46880 -3;47009 -6;47145 -3;47181 -1;47213 -2;47244 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14472 B16512.215;43659 B16512.216;44110 B16512.182;44110 B16512.217;45092 B16512.183;44499 B16512.207;46058 B16512.234;46058 B16512.242;46183 B16512.185;44499 B16512.218;46058 B16512.236;46058 B16512.260;46183 B16512.187;46880 B16512.209;47009 B16512.188;47009 B16512.210;47145 B16512.189;44499 B16512.220;46058 B16512.238;46058 B16512.264;46183 B16512.191;46880 B16512.211;47009 B16512.192;47009 B16512.212;47145 B16512.193;46880 B16512.222;47009 B16512.194;47009 B16512.223;47145 B16512.195;47181 B16512.213;47213 B16512.196;47213 B16512.214;47244 B16512.197"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14475 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-687155) 67108864, degreeTerms% "14475 1;14480 -1;23468 -1;24129 -1;32012 -2;34675 -2;40311 -1;40892 -1;32016 -1;34677 -1;40312 -2;40893 -2;44745 -1;44791 -1;44113 -1;45096 -1;46056 -2;46186 -2;47012 -1;47148 -1;46061 -1;46187 -1;47013 -2;47149 -2;47214 -1;47245 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14480 B16512.215;23468 B16512.166;24129 B16512.167;32012 B16512.233;34675 B16512.169;32012 B16512.235;34675 B16512.171;40311 B16512.172;40892 B16512.173;32016 B16512.237;34677 B16512.175;40312 B16512.176;40893 B16512.177;40312 B16512.178;40893 B16512.179;44745 B16512.180;44791 B16512.181;44113 B16512.182;45096 B16512.183;46056 B16512.234;46186 B16512.185;46056 B16512.236;46186 B16512.187;47012 B16512.188;47148 B16512.189;46061 B16512.238;46187 B16512.191;47013 B16512.192;47149 B16512.193;47013 B16512.194;47149 B16512.195;47214 B16512.196;47245 B16512.197"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14475 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-555805) 16777216, degreeTerms% "14475 1;14479 -1;23479 -1;24129 -1;32026 -2;34675 -2;40329 -1;40892 -1;32030 -1;34677 -1;40330 -2;40893 -2;44755 -1;44791 -1;44138 -1;45096 -1;46078 -2;46186 -2;47033 -1;47148 -1;46086 -1;46187 -1;47034 -2;47149 -2;47225 -1;47245 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14479 B16512.215;23479 B16512.224;24129 B16512.167;32026 B16512.239;34675 B16512.169;32026 B16512.262;34675 B16512.171;40329 B16512.202;40892 B16512.173;32030 B16512.226;34677 B16512.175;40330 B16512.204;40893 B16512.177;40330 B16512.227;40893 B16512.179;44755 B16512.206;44791 B16512.181;44138 B16512.217;45096 B16512.183;46078 B16512.242;46186 B16512.185;46078 B16512.260;46186 B16512.187;47033 B16512.210;47148 B16512.189;46086 B16512.221;46187 B16512.191;47034 B16512.212;47149 B16512.193;47034 B16512.223;47149 B16512.195;47225 B16512.214;47245 B16512.197"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14475 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-746539) 33554432, degreeTerms% "14475 1;14478 -1;30843 -1;32012 -1;32026 -1;34675 -1;39807 -1;40311 -1;40329 -1;40892 -1;39820 -1;40312 -1;40330 -1;40893 -1;44590 -1;44745 -1;44755 -1;44791 -1;44486 -1;46056 -1;46078 -1;46186 -1;46860 -1;47012 -1;47033 -1;47148 -1;46876 -1;47013 -1;47034 -1;47149 -1;47184 -1;47214 -1;47225 -1;47245 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14478 B16512.231;30843 B16512.199;32012 B16512.233;32026 B16512.239;34675 B16512.169;39807 B16512.240;40311 B16512.172;40329 B16512.202;40892 B16512.173;39820 B16512.241;40312 B16512.176;40330 B16512.204;40893 B16512.177;44590 B16512.205;44745 B16512.180;44755 B16512.206;44791 B16512.181;44486 B16512.207;46056 B16512.234;46078 B16512.242;46186 B16512.185;46860 B16512.243;47012 B16512.188;47033 B16512.210;47148 B16512.189;46876 B16512.244;47013 B16512.192;47034 B16512.212;47149 B16512.193;47184 B16512.213;47214 B16512.196;47225 B16512.214;47245 B16512.197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-746539) 33554432, degreeTerms% "14475 1;14478 -1;30843 -1;32012 -1;32026 -1;34675 -1;39807 -1;40311 -1;40329 -1;40892 -1;39820 -1;40312 -1;40330 -1;40893 -1;44590 -1;44745 -1;44755 -1;44791 -1;44486 -1;46056 -1;46078 -1;46186 -1;46860 -1;47012 -1;47033 -1;47148 -1;46876 -1;47013 -1;47034 -1;47149 -1;47184 -1;47214 -1;47225 -1;47245 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows16672
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16688

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14475 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-370931) 16777216, degreeTerms% "14475 1;14477 -1;30863 -1;32016 -1;32030 -1;34677 -1;39820 -2;40312 -2;40330 -2;40893 -2;44590 -1;44745 -1;44755 -1;44791 -1;44504 -1;46061 -1;46086 -1;46187 -1;46876 -2;47013 -2;47034 -2;47149 -2;47184 -1;47214 -1;47225 -1;47245 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14477 B16512.215;30863 B16512.232;32016 B16512.237;32030 B16512.226;34677 B16512.175;39820 B16512.241;40312 B16512.176;40330 B16512.204;40893 B16512.177;39820 B16512.268;40312 B16512.178;40330 B16512.227;40893 B16512.179;44590 B16512.205;44745 B16512.180;44755 B16512.206;44791 B16512.181;44504 B16512.220;46061 B16512.238;46086 B16512.221;46187 B16512.191;46876 B16512.244;47013 B16512.192;47034 B16512.212;47149 B16512.193;46876 B16512.270;47013 B16512.194;47034 B16512.223;47149 B16512.195;47184 B16512.213;47214 B16512.196;47225 B16512.214;47245 B16512.197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14475 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-322881) 16777216, degreeTerms% "14475 1;14476 -1;43664 -1;44113 -1;44138 -1;45096 -1;44486 -2;46056 -2;46078 -2;46186 -2;46860 -1;47012 -1;47033 -1;47148 -1;44504 -1;46061 -1;46086 -1;46187 -1;46876 -2;47013 -2;47034 -2;47149 -2;47184 -1;47214 -1;47225 -1;47245 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14476 B16512.215;43664 B16512.216;44113 B16512.182;44138 B16512.217;45096 B16512.183;44486 B16512.207;46056 B16512.234;46078 B16512.242;46186 B16512.185;44486 B16512.218;46056 B16512.236;46078 B16512.260;46186 B16512.187;46860 B16512.243;47012 B16512.188;47033 B16512.210;47148 B16512.189;44504 B16512.220;46061 B16512.238;46086 B16512.221;46187 B16512.191;46876 B16512.244;47013 B16512.192;47034 B16512.212;47149 B16512.193;46876 B16512.270;47013 B16512.194;47034 B16512.223;47149 B16512.195;47184 B16512.213;47214 B16512.196;47225 B16512.214;47245 B16512.197"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14481 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-70653) 1048576, degreeTerms% "14481 1;14485 -1;23480 -1;24130 -1;32021 -2;34678 -2;40332 -1;40894 -1;32031 -1;34684 -1;40335 -2;40896 -2;44757 -1;44792 -1;44146 -1;45106 -1;46075 -2;46195 -2;47044 -1;47159 -1;46089 -1;46198 -1;47046 -2;47161 -2;47226 -1;47246 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14485 B16512.165;23480 B16512.166;24130 B16512.167;32021 B16512.233;34678 B16512.169;32021 B16512.235;34678 B16512.171;40332 B16512.172;40894 B16512.173;32031 B16512.174;34684 B16512.175;40335 B16512.176;40896 B16512.177;40335 B16512.178;40896 B16512.179;44757 B16512.180;44792 B16512.181;44146 B16512.182;45106 B16512.183;46075 B16512.234;46195 B16512.185;46075 B16512.236;46195 B16512.187;47044 B16512.188;47159 B16512.189;46089 B16512.190;46198 B16512.191;47046 B16512.192;47161 B16512.193;47046 B16512.194;47161 B16512.195;47226 B16512.196;47246 B16512.197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-70653) 1048576, degreeTerms% "14481 1;14485 -1;23480 -1;24130 -1;32021 -2;34678 -2;40332 -1;40894 -1;32031 -1;34684 -1;40335 -2;40896 -2;44757 -1;44792 -1;44146 -1;45106 -1;46075 -2;46195 -2;47044 -1;47159 -1;46089 -1;46198 -1;47046 -2;47161 -2;47226 -1;47246 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14481 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-753637) 67108864, degreeTerms% "14481 1;14484 -1;30837 -1;32021 -2;34678 -1;39801 -1;40332 -2;40894 -1;39815 -1;40335 -2;40896 -1;44592 -1;44757 -2;44792 -1;44483 -1;46075 -2;46195 -1;46856 -1;47044 -2;47159 -1;46872 -1;47046 -2;47161 -1;47192 -1;47226 -2;47246 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14484 B16512.231;30837 B16512.199;32021 B16512.233;32021 B16512.239;34678 B16512.169;39801 B16512.240;40332 B16512.172;40332 B16512.202;40894 B16512.173;39815 B16512.241;40335 B16512.176;40335 B16512.204;40896 B16512.177;44592 B16512.205;44757 B16512.180;44757 B16512.206;44792 B16512.181;44483 B16512.207;46075 B16512.234;46075 B16512.242;46195 B16512.185;46856 B16512.243;47044 B16512.188;47044 B16512.210;47159 B16512.189;46872 B16512.244;47046 B16512.192;47046 B16512.212;47161 B16512.193;47192 B16512.213;47226 B16512.196;47226 B16512.214;47246 B16512.197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-753637) 67108864, degreeTerms% "14481 1;14484 -1;30837 -1;32021 -2;34678 -1;39801 -1;40332 -2;40894 -1;39815 -1;40335 -2;40896 -1;44592 -1;44757 -2;44792 -1;44483 -1;46075 -2;46195 -1;46856 -1;47044 -2;47159 -1;46872 -1;47046 -2;47161 -1;47192 -1;47226 -2;47246 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14481 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-880929) 67108864, degreeTerms% "14481 1;14483 -1;30864 -1;32031 -2;34684 -1;39815 -2;40335 -4;40896 -2;44592 -1;44757 -2;44792 -1;44517 -1;46089 -2;46198 -1;46872 -2;47046 -4;47161 -2;47192 -1;47226 -2;47246 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14483 B16512.215;30864 B16512.232;32031 B16512.174;32031 B16512.226;34684 B16512.175;39815 B16512.241;40335 B16512.176;40335 B16512.204;40896 B16512.177;39815 B16512.268;40335 B16512.178;40335 B16512.227;40896 B16512.179;44592 B16512.205;44757 B16512.180;44757 B16512.206;44792 B16512.181;44517 B16512.220;46089 B16512.190;46089 B16512.221;46198 B16512.191;46872 B16512.244;47046 B16512.192;47046 B16512.212;47161 B16512.193;46872 B16512.270;47046 B16512.194;47046 B16512.223;47161 B16512.195;47192 B16512.213;47226 B16512.196;47226 B16512.214;47246 B16512.197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14481 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1915715) 67108864, degreeTerms% "14481 1;14482 -1;43678 -1;44146 -2;45106 -1;44483 -2;46075 -4;46195 -2;46856 -1;47044 -2;47159 -1;44517 -1;46089 -2;46198 -1;46872 -2;47046 -4;47161 -2;47192 -1;47226 -2;47246 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14482 B16512.215;43678 B16512.216;44146 B16512.182;44146 B16512.217;45106 B16512.183;44483 B16512.207;46075 B16512.234;46075 B16512.242;46195 B16512.185;44483 B16512.218;46075 B16512.236;46075 B16512.260;46195 B16512.187;46856 B16512.243;47044 B16512.188;47044 B16512.210;47159 B16512.189;44517 B16512.220;46089 B16512.190;46089 B16512.221;46198 B16512.191;46872 B16512.244;47046 B16512.192;47046 B16512.212;47161 B16512.193;46872 B16512.270;47046 B16512.194;47046 B16512.223;47161 B16512.195;47192 B16512.213;47226 B16512.196;47226 B16512.214;47246 B16512.197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14486 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-114297) 8388608, degreeTerms% "14486 1;14490 -1;23481 -1;24131 -1;32022 -1;34679 -1;32027 -2;34681 -2;40333 -2;40895 -2;40337 -1;40898 -1;44758 -1;44793 -1;44147 -1;45107 -1;46076 -1;46196 -1;46082 -2;46197 -2;47045 -2;47160 -2;47047 -1;47162 -1;47227 -1;47247 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14490 B16512.165;23481 B16512.166;24131 B16512.167;32022 B16512.233;34679 B16512.169;32027 B16512.235;34681 B16512.171;40333 B16512.172;40895 B16512.173;32027 B16512.237;34681 B16512.175;40333 B16512.176;40895 B16512.177;40337 B16512.178;40898 B16512.179;44758 B16512.180;44793 B16512.181;44147 B16512.182;45107 B16512.183;46076 B16512.234;46196 B16512.185;46082 B16512.236;46197 B16512.187;47045 B16512.188;47160 B16512.189;46082 B16512.238;46197 B16512.191;47045 B16512.192;47160 B16512.193;47047 B16512.194;47162 B16512.195;47227 B16512.196;47247 B16512.197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-114297) 8388608, degreeTerms% "14486 1;14490 -1;23481 -1;24131 -1;32022 -1;34679 -1;32027 -2;34681 -2;40333 -2;40895 -2;40337 -1;40898 -1;44758 -1;44793 -1;44147 -1;45107 -1;46076 -1;46196 -1;46082 -2;46197 -2;47045 -2;47160 -2;47047 -1;47162 -1;47227 -1;47247 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14486 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-417639) 33554432, degreeTerms% "14486 1;14489 -1;30838 -1;32022 -2;34679 -1;39803 -2;40333 -4;40895 -2;44593 -1;44758 -2;44793 -1;44484 -1;46076 -2;46196 -1;46858 -2;47045 -4;47160 -2;47193 -1;47227 -2;47247 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14489 B16512.215;30838 B16512.199;32022 B16512.233;32022 B16512.239;34679 B16512.169;39803 B16512.240;40333 B16512.172;40333 B16512.202;40895 B16512.173;39803 B16512.241;40333 B16512.176;40333 B16512.204;40895 B16512.177;44593 B16512.205;44758 B16512.180;44758 B16512.206;44793 B16512.181;44484 B16512.207;46076 B16512.234;46076 B16512.242;46196 B16512.185;46858 B16512.243;47045 B16512.188;47045 B16512.210;47160 B16512.189;46858 B16512.244;47045 B16512.192;47045 B16512.212;47160 B16512.193;47193 B16512.213;47227 B16512.196;47227 B16512.214;47247 B16512.197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14486 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-79167) 67108864, degreeTerms% "14486 1;14488 -1;30844 -1;32027 -2;34681 -1;39803 -1;40333 -2;40895 -1;39817 -1;40337 -2;40898 -1;44593 -1;44758 -2;44793 -1;44491 -1;46082 -2;46197 -1;46858 -1;47045 -2;47160 -1;46874 -1;47047 -2;47162 -1;47193 -1;47227 -2;47247 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14488 B16512.228;30844 B16512.229;32027 B16512.235;32027 B16512.262;34681 B16512.171;39803 B16512.240;40333 B16512.172;40333 B16512.202;40895 B16512.173;39817 B16512.268;40337 B16512.178;40337 B16512.227;40898 B16512.179;44593 B16512.205;44758 B16512.180;44758 B16512.206;44793 B16512.181;44491 B16512.218;46082 B16512.236;46082 B16512.260;46197 B16512.187;46858 B16512.243;47045 B16512.188;47045 B16512.210;47160 B16512.189;46874 B16512.270;47047 B16512.194;47047 B16512.223;47162 B16512.195;47193 B16512.213;47227 B16512.196;47227 B16512.214;47247 B16512.197"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-79167) 67108864, degreeTerms% "14486 1;14488 -1;30844 -1;32027 -2;34681 -1;39803 -1;40333 -2;40895 -1;39817 -1;40337 -2;40898 -1;44593 -1;44758 -2;44793 -1;44491 -1;46082 -2;46197 -1;46858 -1;47045 -2;47160 -1;46874 -1;47047 -2;47162 -1;47193 -1;47227 -2;47247 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14486 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-743627) 67108864, degreeTerms% "14486 1;14487 -1;43679 -1;44147 -2;45107 -1;44484 -1;46076 -2;46196 -1;44491 -2;46082 -4;46197 -2;46858 -2;47045 -4;47160 -2;46874 -1;47047 -2;47162 -1;47193 -1;47227 -2;47247 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14487 B16512.215;43679 B16512.216;44147 B16512.182;44147 B16512.217;45107 B16512.183;44484 B16512.207;46076 B16512.234;46076 B16512.242;46196 B16512.185;44491 B16512.218;46082 B16512.236;46082 B16512.260;46197 B16512.187;46858 B16512.243;47045 B16512.188;47045 B16512.210;47160 B16512.189;44491 B16512.220;46082 B16512.238;46082 B16512.264;46197 B16512.191;46858 B16512.244;47045 B16512.192;47045 B16512.212;47160 B16512.193;46874 B16512.270;47047 B16512.194;47047 B16512.223;47162 B16512.195;47193 B16512.213;47227 B16512.196;47227 B16512.214;47247 B16512.197"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14491 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1651449) 67108864, degreeTerms% "14491 1;14496 -1;24412 -1;25586 -1;32900 -1;35580 -1;32910 -2;35588 -2;41355 -2;41833 -2;44966 -1;45065 -1;45884 -1;46090 -1;32921 -1;35596 -1;44976 -1;45073 -1;41374 -2;41853 -2;45905 -2;46112 -2;45917 -1;46123 -1;47252 -1;47284 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14496 B16512.272;24412 B16512.273;25586 B16512.274;32900 B16512.275;35580 B16512.276;32910 B16512.277;35588 B16512.278;41355 B16512.279;41833 B16512.280;32910 B16512.281;35588 B16512.282;41355 B16512.283;41833 B16512.284;44966 B16512.285;45065 B16512.286;45884 B16512.287;46090 B16512.288;32921 B16512.289;35596 B16512.290;44976 B16512.291;45073 B16512.292;41374 B16512.293;41853 B16512.294;45905 B16512.295;46112 B16512.296;41374 B16512.297;41853 B16512.298;45905 B16512.299;46112 B16512.300;45917 B16512.301;46123 B16512.302;47252 B16512.303;47284 B16512.304"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14491 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1592463) 67108864, degreeTerms% "14491 1;14495 -1;24424 -1;25586 -1;32936 -1;35580 -1;32951 -2;35588 -2;41384 -2;41833 -2;44992 -1;45065 -1;45925 -1;46090 -1;32955 -1;35596 -1;44998 -1;45073 -1;41392 -2;41853 -2;45932 -2;46112 -2;45940 -1;46123 -1;47263 -1;47284 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14495 B16512.272;24424 B16512.305;25586 B16512.274;32936 B16512.306;35580 B16512.276;32951 B16512.307;35588 B16512.278;41384 B16512.308;41833 B16512.280;32951 B16512.309;35588 B16512.282;41384 B16512.310;41833 B16512.284;44992 B16512.311;45065 B16512.286;45925 B16512.312;46090 B16512.288;32955 B16512.313;35596 B16512.290;44998 B16512.314;45073 B16512.292;41392 B16512.315;41853 B16512.294;45932 B16512.316;46112 B16512.296;41392 B16512.317;41853 B16512.298;45932 B16512.318;46112 B16512.300;45940 B16512.319;46123 B16512.302;47263 B16512.320;47284 B16512.304"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows16688
end
