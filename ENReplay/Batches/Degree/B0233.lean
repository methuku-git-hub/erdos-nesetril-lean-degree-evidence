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
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14784
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P023
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P043
public import ENReplay.Keys.P045
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P058
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14912

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12628 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1163511) 67108864, degreeTerms% "12628 1;12629 -1;26751 -1;28785 -1;31417 -1;33595 -1;32299 -1;35306 -1;38837 -1;39355 -1;38153 -1;38540 -1;39197 -1;40418 -1;43869 -1;43978 -1;44182 -1;44236 -1;38908 -1;41029 -2;45138 -2;45194 -2;41620 -1;45307 -2;45367 -2;45437 -1;45522 -2;45606 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12629 B14784.229;26751 B14784.216;28785 B14784.164;31417 B14784.192;33595 B14784.165;32299 B14784.206;35306 B14784.166;38837 B14784.226;39355 B14784.167;38153 B14784.213;38540 B14784.168;39197 B14784.194;40418 B14784.169;43869 B14784.207;43978 B14784.170;44182 B14784.227;44236 B14784.171;38908 B14784.217;41029 B14784.180;45138 B14784.200;45194 B14784.181;41029 B14784.210;41620 B14784.182;45307 B14784.201;45367 B14784.183;45138 B14784.228;45307 B14784.221;45437 B14784.202;45522 B14784.185;45194 B14784.211;45367 B14784.222;45522 B14784.203;45606 B14784.187"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12628 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1163511) 67108864, degreeTerms% "12628 1;12629 -1;26751 -1;32299 -1;38153 -1;43869 -1;28785 -1;35306 -1;38540 -1;43978 -1;31417 -1;38837 -1;39197 -1;44182 -1;33595 -1;39355 -1;40418 -1;44236 -1;38908 -1;41029 -2;45138 -2;45194 -2;41620 -1;45307 -2;45367 -2;45437 -1;45522 -2;45606 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12629 B14784.229;26751 B14784.216;28785 B14784.164;31417 B14784.192;33595 B14784.165;32299 B14784.206;35306 B14784.166;38837 B14784.226;39355 B14784.167;38153 B14784.213;38540 B14784.168;39197 B14784.194;40418 B14784.169;43869 B14784.207;43978 B14784.170;44182 B14784.227;44236 B14784.171;38908 B14784.217;41029 B14784.180;45138 B14784.200;45194 B14784.181;41029 B14784.210;41620 B14784.182;45307 B14784.201;45367 B14784.183;45138 B14784.228;45307 B14784.221;45437 B14784.202;45522 B14784.185;45194 B14784.211;45367 B14784.222;45522 B14784.203;45606 B14784.187"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12632 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-186889) 16777216, degreeTerms% "12632 1;12638 -1;22279 -1;23735 -1;25404 -1;32783 -1;28387 -1;33238 -1;32820 -1;38757 -1;28780 -1;33592 -1;35304 -1;39353 -1;38542 -1;40419 -1;43979 -1;44237 -1;32300 -1;43893 -1;35313 -1;44005 -1;38863 -1;44211 -1;39397 -1;44264 -1;41027 -1;45193 -1;41602 -1;45366 -1;45334 -1;45523 -1;45394 -1;45607 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12638 B14784.155;22279 B14784.156;23735 B14784.157;25404 B14784.158;32783 B14784.159;28387 B14784.160;33238 B14784.161;32820 B14784.162;38757 B14784.163;28780 B14784.164;33592 B14784.165;35304 B14784.166;39353 B14784.167;38542 B14784.168;40419 B14784.169;43979 B14784.170;44237 B14784.171;32300 B14784.172;43893 B14784.173;35313 B14784.174;44005 B14784.175;38863 B14784.219;44211 B14784.220;39397 B14784.178;44264 B14784.179;41027 B14784.180;45193 B14784.181;41602 B14784.230;45366 B14784.183;45334 B14784.221;45523 B14784.185;45394 B14784.222;45607 B14784.187"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12632 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-712917) 33554432, degreeTerms% "12632 1;12637 -1;22762 -1;23735 -1;28399 -1;32783 -1;29013 -1;33238 -1;33273 -1;38757 -1;31414 -1;33592 -1;38836 -1;39353 -1;39199 -1;40419 -1;44183 -1;44237 -1;38167 -1;43893 -1;38578 -1;44005 -1;39248 -1;44211 -1;40443 -1;44264 -1;45137 -1;45193 -1;45306 -1;45366 -1;45438 -1;45523 -1;45543 -1;45607 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12637 B14784.155;22762 B14784.188;23735 B14784.157;28399 B14784.189;32783 B14784.159;29013 B14784.190;33238 B14784.161;33273 B14784.191;38757 B14784.163;31414 B14784.192;33592 B14784.165;38836 B14784.193;39353 B14784.167;39199 B14784.194;40419 B14784.169;44183 B14784.195;44237 B14784.171;38167 B14784.196;43893 B14784.173;38578 B14784.197;44005 B14784.175;39248 B14784.198;44211 B14784.220;40443 B14784.199;44264 B14784.179;45137 B14784.200;45193 B14784.181;45306 B14784.201;45366 B14784.183;45438 B14784.202;45523 B14784.185;45543 B14784.203;45607 B14784.187"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12632 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1082883) 67108864, degreeTerms% "12632 1;12636 -1;22302 -1;25404 -1;28399 -1;32783 -1;23757 -1;32820 -1;33273 -1;38757 -1;32272 -1;35304 -1;38836 -1;39353 -1;43870 -1;43979 -1;44183 -1;44237 -1;28812 -1;35313 -1;38578 -1;44005 -1;33633 -1;39397 -1;40443 -1;44264 -1;41010 -1;41602 -1;45306 -1;45366 -1;45224 -1;45394 -1;45543 -1;45607 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12636 B14784.155;22302 B14784.204;25404 B14784.158;28399 B14784.189;32783 B14784.159;23757 B14784.205;32820 B14784.162;33273 B14784.191;38757 B14784.163;32272 B14784.206;35304 B14784.166;38836 B14784.193;39353 B14784.167;43870 B14784.207;43979 B14784.170;44183 B14784.195;44237 B14784.171;28812 B14784.208;35313 B14784.174;38578 B14784.197;44005 B14784.175;33633 B14784.209;39397 B14784.178;40443 B14784.199;44264 B14784.179;41010 B14784.210;41602 B14784.230;45306 B14784.201;45366 B14784.183;45224 B14784.211;45394 B14784.222;45543 B14784.203;45607 B14784.187"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12632 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1438575) 67108864, degreeTerms% "12632 1;12635 -1;22800 -1;28387 -1;29013 -1;33238 -1;23757 -1;32820 -1;33273 -1;38757 -1;38155 -1;38542 -1;39199 -1;40419 -1;43870 -1;43979 -1;44183 -1;44237 -1;31462 -1;38863 -1;39248 -1;44211 -1;33633 -1;39397 -1;40443 -1;44264 -1;45146 -1;45334 -1;45438 -1;45523 -1;45224 -1;45394 -1;45543 -1;45607 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12635 B14784.155;22800 B14784.212;28387 B14784.160;29013 B14784.190;33238 B14784.161;23757 B14784.205;32820 B14784.162;33273 B14784.191;38757 B14784.163;38155 B14784.213;38542 B14784.168;39199 B14784.194;40419 B14784.169;43870 B14784.207;43979 B14784.170;44183 B14784.195;44237 B14784.171;31462 B14784.214;38863 B14784.219;39248 B14784.198;44211 B14784.220;33633 B14784.209;39397 B14784.178;40443 B14784.199;44264 B14784.179;45146 B14784.215;45334 B14784.221;45438 B14784.202;45523 B14784.185;45224 B14784.211;45394 B14784.222;45543 B14784.203;45607 B14784.187"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12632 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2408979) 67108864, degreeTerms% "12632 1;12634 -1;26721 -1;28780 -1;31414 -1;33592 -1;32272 -1;35304 -1;38836 -1;39353 -1;38155 -1;38542 -1;39199 -1;40419 -1;43870 -1;43979 -1;44183 -1;44237 -1;38882 -1;41027 -1;45137 -1;45193 -1;41010 -1;41602 -1;45306 -1;45366 -1;45146 -1;45334 -1;45438 -1;45523 -1;45224 -1;45394 -1;45543 -1;45607 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12634 B14784.155;26721 B14784.216;28780 B14784.164;31414 B14784.192;33592 B14784.165;32272 B14784.206;35304 B14784.166;38836 B14784.193;39353 B14784.167;38155 B14784.213;38542 B14784.168;39199 B14784.194;40419 B14784.169;43870 B14784.207;43979 B14784.170;44183 B14784.195;44237 B14784.171;38882 B14784.217;41027 B14784.180;45137 B14784.200;45193 B14784.181;41010 B14784.210;41602 B14784.230;45306 B14784.201;45366 B14784.183;45146 B14784.215;45334 B14784.221;45438 B14784.202;45523 B14784.185;45224 B14784.211;45394 B14784.222;45543 B14784.203;45607 B14784.187"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12632 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2329967) 67108864, degreeTerms% "12632 1;12633 -1;26766 -1;32300 -1;38167 -1;43893 -1;28812 -1;35313 -1;38578 -1;44005 -1;31462 -1;38863 -1;39248 -1;44211 -1;33633 -1;39397 -1;40443 -1;44264 -1;38882 -1;41027 -1;45137 -1;45193 -1;41010 -1;41602 -1;45306 -1;45366 -1;45146 -1;45334 -1;45438 -1;45523 -1;45224 -1;45394 -1;45543 -1;45607 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12633 B14784.155;26766 B14784.218;32300 B14784.172;38167 B14784.196;43893 B14784.173;28812 B14784.208;35313 B14784.174;38578 B14784.197;44005 B14784.175;31462 B14784.214;38863 B14784.219;39248 B14784.198;44211 B14784.220;33633 B14784.209;39397 B14784.178;40443 B14784.199;44264 B14784.179;38882 B14784.217;41027 B14784.180;45137 B14784.200;45193 B14784.181;41010 B14784.210;41602 B14784.230;45306 B14784.201;45366 B14784.183;45146 B14784.215;45334 B14784.221;45438 B14784.202;45523 B14784.185;45224 B14784.211;45394 B14784.222;45543 B14784.203;45607 B14784.187"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12639 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-539819) 67108864, degreeTerms% "12639 1;12645 -1;22280 -1;23736 -1;25407 -1;32785 -1;28383 -1;33236 -1;32838 -1;38759 -1;28781 -1;33593 -1;35307 -1;39357 -1;38539 -1;40417 -1;43981 -1;44238 -1;32302 -1;43904 -1;35338 -1;44016 -1;38862 -1;44210 -1;39418 -1;44278 -1;41031 -1;45195 -1;41622 -1;45368 -1;45341 -1;45524 -1;45401 -1;45608 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12645 B14784.155;22280 B14784.156;23736 B14784.157;25407 B14784.158;32785 B14784.159;28383 B14784.160;33236 B14784.161;32838 B14784.162;38759 B14784.163;28781 B14784.164;33593 B14784.165;35307 B14784.166;39357 B14784.167;38539 B14784.168;40417 B14784.169;43981 B14784.170;44238 B14784.171;32302 B14784.172;43904 B14784.173;35338 B14784.174;44016 B14784.175;38862 B14784.176;44210 B14784.177;39418 B14784.178;44278 B14784.179;41031 B14784.180;45195 B14784.181;41622 B14784.182;45368 B14784.183;45341 B14784.184;45524 B14784.185;45401 B14784.186;45608 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12639 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-129965) 16777216, degreeTerms% "12639 1;12644 -1;22763 -1;23736 -1;28416 -1;32785 -1;29009 -1;33236 -1;33291 -1;38759 -1;31415 -1;33593 -1;38838 -1;39357 -1;39196 -1;40417 -1;44185 -1;44238 -1;38169 -1;43904 -1;38591 -1;44016 -1;39227 -1;44210 -1;40455 -1;44278 -1;45139 -1;45195 -1;45308 -1;45368 -1;45439 -1;45524 -1;45552 -1;45608 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12644 B14784.155;22763 B14784.188;23736 B14784.157;28416 B14784.189;32785 B14784.159;29009 B14784.190;33236 B14784.161;33291 B14784.191;38759 B14784.163;31415 B14784.192;33593 B14784.165;38838 B14784.226;39357 B14784.167;39196 B14784.194;40417 B14784.169;44185 B14784.227;44238 B14784.171;38169 B14784.196;43904 B14784.173;38591 B14784.197;44016 B14784.175;39227 B14784.198;44210 B14784.177;40455 B14784.199;44278 B14784.179;45139 B14784.200;45195 B14784.181;45308 B14784.201;45368 B14784.183;45439 B14784.202;45524 B14784.185;45552 B14784.203;45608 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12639 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-830329) 67108864, degreeTerms% "12639 1;12643 -1;22317 -1;25407 -1;28416 -1;32785 -1;23767 -1;32838 -1;33291 -1;38759 -1;32312 -1;35307 -1;38838 -1;39357 -1;43871 -1;43981 -1;44185 -1;44238 -1;28839 -1;35338 -1;38591 -1;44016 -1;33651 -1;39418 -1;40455 -1;44278 -1;41059 -1;41622 -1;45308 -1;45368 -1;45254 -1;45401 -1;45552 -1;45608 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12643 B14784.155;22317 B14784.204;25407 B14784.158;28416 B14784.189;32785 B14784.159;23767 B14784.205;32838 B14784.162;33291 B14784.191;38759 B14784.163;32312 B14784.206;35307 B14784.166;38838 B14784.226;39357 B14784.167;43871 B14784.207;43981 B14784.170;44185 B14784.227;44238 B14784.171;28839 B14784.208;35338 B14784.174;38591 B14784.197;44016 B14784.175;33651 B14784.209;39418 B14784.178;40455 B14784.199;44278 B14784.179;41059 B14784.210;41622 B14784.182;45308 B14784.201;45368 B14784.183;45254 B14784.211;45401 B14784.186;45552 B14784.203;45608 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12639 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-238789) 16777216, degreeTerms% "12639 1;12642 -1;22778 -1;28383 -1;29009 -1;33236 -1;23767 -1;32838 -1;33291 -1;38759 -1;38152 -1;38539 -1;39196 -1;40417 -1;43871 -1;43981 -1;44185 -1;44238 -1;31444 -1;38862 -1;39227 -1;44210 -1;33651 -1;39418 -1;40455 -1;44278 -1;45170 -1;45341 -1;45439 -1;45524 -1;45254 -1;45401 -1;45552 -1;45608 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12642 B14784.155;22778 B14784.212;28383 B14784.160;29009 B14784.190;33236 B14784.161;23767 B14784.205;32838 B14784.162;33291 B14784.191;38759 B14784.163;38152 B14784.213;38539 B14784.168;39196 B14784.194;40417 B14784.169;43871 B14784.207;43981 B14784.170;44185 B14784.227;44238 B14784.171;31444 B14784.214;38862 B14784.176;39227 B14784.198;44210 B14784.177;33651 B14784.209;39418 B14784.178;40455 B14784.199;44278 B14784.179;45170 B14784.215;45341 B14784.184;45439 B14784.202;45524 B14784.185;45254 B14784.211;45401 B14784.186;45552 B14784.203;45608 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12639 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-356863) 33554432, degreeTerms% "12639 1;12641 -1;26730 -1;28781 -1;31415 -1;33593 -1;32312 -1;35307 -1;38838 -1;39357 -1;38152 -1;38539 -1;39196 -1;40417 -1;43871 -1;43981 -1;44185 -1;44238 -1;38891 -1;41031 -1;45139 -1;45195 -1;41059 -1;41622 -1;45308 -1;45368 -1;45170 -1;45341 -1;45439 -1;45524 -1;45254 -1;45401 -1;45552 -1;45608 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12641 B14784.155;26730 B14784.216;28781 B14784.164;31415 B14784.192;33593 B14784.165;32312 B14784.206;35307 B14784.166;38838 B14784.226;39357 B14784.167;38152 B14784.213;38539 B14784.168;39196 B14784.194;40417 B14784.169;43871 B14784.207;43981 B14784.170;44185 B14784.227;44238 B14784.171;38891 B14784.217;41031 B14784.180;45139 B14784.200;45195 B14784.181;41059 B14784.210;41622 B14784.182;45308 B14784.201;45368 B14784.183;45170 B14784.215;45341 B14784.184;45439 B14784.202;45524 B14784.185;45254 B14784.211;45401 B14784.186;45552 B14784.203;45608 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12639 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-525099) 33554432, degreeTerms% "12639 1;12640 -1;26771 -1;32302 -1;38169 -1;43904 -1;28839 -1;35338 -1;38591 -1;44016 -1;31444 -1;38862 -1;39227 -1;44210 -1;33651 -1;39418 -1;40455 -1;44278 -1;38891 -1;41031 -1;45139 -1;45195 -1;41059 -1;41622 -1;45308 -1;45368 -1;45170 -1;45341 -1;45439 -1;45524 -1;45254 -1;45401 -1;45552 -1;45608 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12640 B14784.155;26771 B14784.218;32302 B14784.172;38169 B14784.196;43904 B14784.173;28839 B14784.208;35338 B14784.174;38591 B14784.197;44016 B14784.175;31444 B14784.214;38862 B14784.176;39227 B14784.198;44210 B14784.177;33651 B14784.209;39418 B14784.178;40455 B14784.199;44278 B14784.179;38891 B14784.217;41031 B14784.180;45139 B14784.200;45195 B14784.181;41059 B14784.210;41622 B14784.182;45308 B14784.201;45368 B14784.183;45170 B14784.215;45341 B14784.184;45439 B14784.202;45524 B14784.185;45254 B14784.211;45401 B14784.186;45552 B14784.203;45608 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12646 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-922835) 67108864, degreeTerms% "12646 1;12649 -1;22281 -1;23737 -1;25392 -1;32786 -2;28388 -1;33250 -1;38760 -1;28786 -1;33596 -1;35292 -2;39358 -2;38555 -1;40428 -1;43982 -2;44239 -2;32276 -1;43873 -1;38839 -1;44186 -1;40992 -1;45196 -1;41588 -1;45369 -2;45309 -1;45525 -1;45609 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12649 B14784.229;22281 B14784.156;23737 B14784.157;25392 B14784.158;32786 B14784.159;28388 B14784.160;33250 B14784.161;32786 B14784.162;38760 B14784.163;28786 B14784.164;33596 B14784.165;35292 B14784.166;39358 B14784.167;38555 B14784.168;40428 B14784.169;43982 B14784.170;44239 B14784.171;32276 B14784.172;43873 B14784.173;35292 B14784.174;43982 B14784.175;38839 B14784.219;44186 B14784.220;39358 B14784.178;44239 B14784.179;40992 B14784.180;45196 B14784.181;41588 B14784.182;45369 B14784.183;45309 B14784.221;45525 B14784.185;45369 B14784.222;45609 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12646 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-260747) 16777216, degreeTerms% "12646 1;12648 -1;22788 -1;23737 -1;28388 -1;32786 -1;29035 -1;33250 -2;38760 -1;31445 -1;33596 -1;38839 -1;39358 -1;39239 -2;40428 -2;44186 -2;44239 -2;38162 -1;43873 -1;38555 -1;43982 -1;45128 -1;45196 -1;45309 -1;45369 -1;45440 -1;45525 -2;45609 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12648 B14784.229;22788 B14784.188;23737 B14784.157;28388 B14784.189;32786 B14784.159;29035 B14784.190;33250 B14784.161;33250 B14784.191;38760 B14784.163;31445 B14784.192;33596 B14784.165;38839 B14784.193;39358 B14784.167;39239 B14784.194;40428 B14784.169;44186 B14784.195;44239 B14784.171;38162 B14784.223;43873 B14784.173;38555 B14784.197;43982 B14784.175;39239 B14784.198;44186 B14784.220;40428 B14784.199;44239 B14784.179;45128 B14784.224;45196 B14784.181;45309 B14784.201;45369 B14784.183;45440 B14784.202;45525 B14784.185;45525 B14784.203;45609 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14912
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14928

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12646 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-922835) 67108864, degreeTerms% "12646 1;12649 -1;22281 -1;25392 -1;28388 -1;32786 -2;23737 -1;33250 -1;38760 -1;32276 -1;35292 -2;38839 -1;39358 -2;43873 -1;43982 -2;44186 -1;44239 -2;28786 -1;38555 -1;33596 -1;40428 -1;40992 -1;41588 -1;45309 -1;45369 -2;45196 -1;45525 -1;45609 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12649 B14784.229;22281 B14784.156;23737 B14784.157;25392 B14784.158;32786 B14784.159;28388 B14784.160;33250 B14784.161;32786 B14784.162;38760 B14784.163;28786 B14784.164;33596 B14784.165;35292 B14784.166;39358 B14784.167;38555 B14784.168;40428 B14784.169;43982 B14784.170;44239 B14784.171;32276 B14784.172;43873 B14784.173;35292 B14784.174;43982 B14784.175;38839 B14784.219;44186 B14784.220;39358 B14784.178;44239 B14784.179;40992 B14784.180;45196 B14784.181;41588 B14784.182;45369 B14784.183;45309 B14784.221;45525 B14784.185;45369 B14784.222;45609 B14784.187"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12646 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-260747) 16777216, degreeTerms% "12646 1;12648 -1;22788 -1;28388 -1;29035 -1;33250 -2;23737 -1;32786 -1;38760 -1;38162 -1;38555 -1;39239 -2;40428 -2;43873 -1;43982 -1;44186 -2;44239 -2;31445 -1;38839 -1;33596 -1;39358 -1;45128 -1;45309 -1;45440 -1;45525 -2;45196 -1;45369 -1;45609 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12648 B14784.229;22788 B14784.188;23737 B14784.157;28388 B14784.189;32786 B14784.159;29035 B14784.190;33250 B14784.161;33250 B14784.191;38760 B14784.163;31445 B14784.192;33596 B14784.165;38839 B14784.193;39358 B14784.167;39239 B14784.194;40428 B14784.169;44186 B14784.195;44239 B14784.171;38162 B14784.223;43873 B14784.173;38555 B14784.197;43982 B14784.175;39239 B14784.198;44186 B14784.220;40428 B14784.199;44239 B14784.179;45128 B14784.224;45196 B14784.181;45309 B14784.201;45369 B14784.183;45440 B14784.202;45525 B14784.185;45525 B14784.203;45609 B14784.187"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12646 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-714459) 67108864, degreeTerms% "12646 1;12647 -1;26752 -1;28786 -1;31445 -1;33596 -1;32276 -1;35292 -1;38839 -1;39358 -1;38162 -1;38555 -1;39239 -1;40428 -1;43873 -1;43982 -1;44186 -1;44239 -1;38902 -1;40992 -2;45128 -2;45196 -2;41588 -1;45309 -2;45369 -2;45440 -1;45525 -2;45609 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12647 B14784.229;26752 B14784.216;28786 B14784.164;31445 B14784.192;33596 B14784.165;32276 B14784.206;35292 B14784.166;38839 B14784.193;39358 B14784.167;38162 B14784.213;38555 B14784.168;39239 B14784.194;40428 B14784.169;43873 B14784.207;43982 B14784.170;44186 B14784.195;44239 B14784.171;38902 B14784.217;40992 B14784.180;45128 B14784.224;45196 B14784.181;40992 B14784.210;41588 B14784.182;45309 B14784.201;45369 B14784.183;45128 B14784.215;45309 B14784.221;45440 B14784.202;45525 B14784.185;45196 B14784.211;45369 B14784.222;45525 B14784.203;45609 B14784.187"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12646 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-714459) 67108864, degreeTerms% "12646 1;12647 -1;26752 -1;32276 -1;38162 -1;43873 -1;28786 -1;35292 -1;38555 -1;43982 -1;31445 -1;38839 -1;39239 -1;44186 -1;33596 -1;39358 -1;40428 -1;44239 -1;38902 -1;40992 -2;45128 -2;45196 -2;41588 -1;45309 -2;45369 -2;45440 -1;45525 -2;45609 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12647 B14784.229;26752 B14784.216;28786 B14784.164;31445 B14784.192;33596 B14784.165;32276 B14784.206;35292 B14784.166;38839 B14784.193;39358 B14784.167;38162 B14784.213;38555 B14784.168;39239 B14784.194;40428 B14784.169;43873 B14784.207;43982 B14784.170;44186 B14784.195;44239 B14784.171;38902 B14784.217;40992 B14784.180;45128 B14784.224;45196 B14784.181;40992 B14784.210;41588 B14784.182;45309 B14784.201;45369 B14784.183;45128 B14784.215;45309 B14784.221;45440 B14784.202;45525 B14784.185;45196 B14784.211;45369 B14784.222;45525 B14784.203;45609 B14784.187"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12650 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1934855) 67108864, degreeTerms% "12650 1;12656 -1;22282 -1;23738 -1;25394 -1;32787 -1;28369 -1;33240 -1;32790 -1;38761 -1;28787 -1;33597 -1;35295 -1;39360 -1;38545 -1;40421 -1;43983 -1;44241 -1;32277 -1;43876 -1;35297 -1;43985 -1;38842 -1;44189 -1;39362 -1;44243 -1;40996 -1;45197 -1;41592 -1;45370 -1;45315 -1;45526 -1;45375 -1;45610 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12656 B14784.155;22282 B14784.156;23738 B14784.157;25394 B14784.158;32787 B14784.159;28369 B14784.160;33240 B14784.161;32790 B14784.162;38761 B14784.163;28787 B14784.164;33597 B14784.165;35295 B14784.166;39360 B14784.167;38545 B14784.168;40421 B14784.169;43983 B14784.170;44241 B14784.171;32277 B14784.172;43876 B14784.173;35297 B14784.174;43985 B14784.175;38842 B14784.219;44189 B14784.220;39362 B14784.178;44243 B14784.179;40996 B14784.180;45197 B14784.181;41592 B14784.182;45370 B14784.183;45315 B14784.221;45526 B14784.185;45375 B14784.222;45610 B14784.187"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12650 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-914027) 33554432, degreeTerms% "12650 1;12655 -1;22789 -1;23738 -1;28394 -1;32787 -1;29020 -1;33240 -1;33253 -1;38761 -1;31446 -1;33597 -1;38840 -1;39360 -1;39232 -1;40421 -1;44187 -1;44241 -1;38164 -1;43876 -1;38558 -1;43985 -1;39205 -1;44189 -1;40431 -1;44243 -1;45131 -1;45197 -1;45310 -1;45370 -1;45441 -1;45526 -1;45528 -1;45610 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12655 B14784.155;22789 B14784.188;23738 B14784.157;28394 B14784.189;32787 B14784.159;29020 B14784.231;33240 B14784.161;33253 B14784.191;38761 B14784.163;31446 B14784.192;33597 B14784.165;38840 B14784.193;39360 B14784.167;39232 B14784.194;40421 B14784.169;44187 B14784.195;44241 B14784.171;38164 B14784.223;43876 B14784.173;38558 B14784.197;43985 B14784.175;39205 B14784.198;44189 B14784.220;40431 B14784.199;44243 B14784.179;45131 B14784.224;45197 B14784.181;45310 B14784.201;45370 B14784.183;45441 B14784.202;45526 B14784.185;45528 B14784.203;45610 B14784.187"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12650 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1560703) 67108864, degreeTerms% "12650 1;12654 -1;22285 -1;25394 -1;28394 -1;32787 -1;23740 -1;32790 -1;33253 -1;38761 -1;32284 -1;35295 -1;38840 -1;39360 -1;43874 -1;43983 -1;44187 -1;44241 -1;28793 -1;35297 -1;38558 -1;43985 -1;33600 -1;39362 -1;40431 -1;44243 -1;40998 -1;41592 -1;45310 -1;45370 -1;45202 -1;45375 -1;45528 -1;45610 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12654 B14784.155;22285 B14784.204;25394 B14784.158;28394 B14784.189;32787 B14784.159;23740 B14784.205;32790 B14784.162;33253 B14784.191;38761 B14784.163;32284 B14784.206;35295 B14784.166;38840 B14784.193;39360 B14784.167;43874 B14784.207;43983 B14784.170;44187 B14784.195;44241 B14784.171;28793 B14784.208;35297 B14784.174;38558 B14784.197;43985 B14784.175;33600 B14784.209;39362 B14784.178;40431 B14784.199;44243 B14784.179;40998 B14784.210;41592 B14784.182;45310 B14784.201;45370 B14784.183;45202 B14784.211;45375 B14784.222;45528 B14784.203;45610 B14784.187"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12650 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1971601) 67108864, degreeTerms% "12650 1;12653 -1;22767 -1;28369 -1;29020 -1;33240 -1;23740 -1;32790 -1;33253 -1;38761 -1;38158 -1;38545 -1;39232 -1;40421 -1;43874 -1;43983 -1;44187 -1;44241 -1;31421 -1;38842 -1;39205 -1;44189 -1;33600 -1;39362 -1;40431 -1;44243 -1;45135 -1;45315 -1;45441 -1;45526 -1;45202 -1;45375 -1;45528 -1;45610 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12653 B14784.155;22767 B14784.212;28369 B14784.160;29020 B14784.231;33240 B14784.161;23740 B14784.205;32790 B14784.162;33253 B14784.191;38761 B14784.163;38158 B14784.213;38545 B14784.168;39232 B14784.194;40421 B14784.169;43874 B14784.207;43983 B14784.170;44187 B14784.195;44241 B14784.171;31421 B14784.214;38842 B14784.219;39205 B14784.198;44189 B14784.220;33600 B14784.209;39362 B14784.178;40431 B14784.199;44243 B14784.179;45135 B14784.215;45315 B14784.221;45441 B14784.202;45526 B14784.185;45202 B14784.211;45375 B14784.222;45528 B14784.203;45610 B14784.187"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12650 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1849137) 67108864, degreeTerms% "12650 1;12652 -1;26753 -1;28787 -1;31446 -1;33597 -1;32284 -1;35295 -1;38840 -1;39360 -1;38158 -1;38545 -1;39232 -1;40421 -1;43874 -1;43983 -1;44187 -1;44241 -1;38904 -1;40996 -1;45131 -1;45197 -1;40998 -1;41592 -1;45310 -1;45370 -1;45135 -1;45315 -1;45441 -1;45526 -1;45202 -1;45375 -1;45528 -1;45610 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12652 B14784.155;26753 B14784.216;28787 B14784.164;31446 B14784.192;33597 B14784.165;32284 B14784.206;35295 B14784.166;38840 B14784.193;39360 B14784.167;38158 B14784.213;38545 B14784.168;39232 B14784.194;40421 B14784.169;43874 B14784.207;43983 B14784.170;44187 B14784.195;44241 B14784.171;38904 B14784.217;40996 B14784.180;45131 B14784.224;45197 B14784.181;40998 B14784.210;41592 B14784.182;45310 B14784.201;45370 B14784.183;45135 B14784.215;45315 B14784.221;45441 B14784.202;45526 B14784.185;45202 B14784.211;45375 B14784.222;45528 B14784.203;45610 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12650 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2625865) 67108864, degreeTerms% "12650 1;12651 -1;26755 -1;32277 -1;38164 -1;43876 -1;28793 -1;35297 -1;38558 -1;43985 -1;31421 -1;38842 -1;39205 -1;44189 -1;33600 -1;39362 -1;40431 -1;44243 -1;38904 -1;40996 -1;45131 -1;45197 -1;40998 -1;41592 -1;45310 -1;45370 -1;45135 -1;45315 -1;45441 -1;45526 -1;45202 -1;45375 -1;45528 -1;45610 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12651 B14784.155;26755 B14784.218;32277 B14784.172;38164 B14784.223;43876 B14784.173;28793 B14784.208;35297 B14784.174;38558 B14784.197;43985 B14784.175;31421 B14784.214;38842 B14784.219;39205 B14784.198;44189 B14784.220;33600 B14784.209;39362 B14784.178;40431 B14784.199;44243 B14784.179;38904 B14784.217;40996 B14784.180;45131 B14784.224;45197 B14784.181;40998 B14784.210;41592 B14784.182;45310 B14784.201;45370 B14784.183;45135 B14784.215;45315 B14784.221;45441 B14784.202;45526 B14784.185;45202 B14784.211;45375 B14784.222;45528 B14784.203;45610 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12657 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-865989) 67108864, degreeTerms% "12657 1;12663 -1;22283 -1;23739 -1;25395 -1;32789 -1;28389 -1;33252 -1;32794 -1;38763 -1;28788 -1;33599 -1;35294 -1;39361 -1;38557 -1;40430 -1;43984 -1;44242 -1;32266 -1;43879 -1;35296 -1;43988 -1;38845 -1;44194 -1;39365 -1;44248 -1;40993 -1;45198 -1;41589 -1;45371 -1;45317 -1;45527 -1;45377 -1;45611 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12663 B14784.155;22283 B14784.156;23739 B14784.157;25395 B14784.158;32789 B14784.159;28389 B14784.160;33252 B14784.161;32794 B14784.162;38763 B14784.163;28788 B14784.164;33599 B14784.165;35294 B14784.166;39361 B14784.167;38557 B14784.168;40430 B14784.169;43984 B14784.170;44242 B14784.171;32266 B14784.172;43879 B14784.173;35296 B14784.174;43988 B14784.175;38845 B14784.219;44194 B14784.220;39365 B14784.178;44248 B14784.179;40993 B14784.180;45198 B14784.181;41589 B14784.182;45371 B14784.183;45317 B14784.221;45527 B14784.185;45377 B14784.222;45611 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12657 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-288595) 33554432, degreeTerms% "12657 1;12662 -1;22790 -1;23739 -1;28396 -1;32789 -1;29036 -1;33252 -1;33259 -1;38763 -1;31447 -1;33599 -1;38841 -1;39361 -1;39240 -1;40430 -1;44188 -1;44242 -1;38168 -1;43879 -1;38563 -1;43988 -1;39244 -1;44194 -1;40437 -1;44248 -1;45130 -1;45198 -1;45311 -1;45371 -1;45442 -1;45527 -1;45531 -1;45611 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12662 B14784.155;22790 B14784.188;23739 B14784.157;28396 B14784.189;32789 B14784.159;29036 B14784.190;33252 B14784.161;33259 B14784.191;38763 B14784.163;31447 B14784.192;33599 B14784.165;38841 B14784.193;39361 B14784.167;39240 B14784.194;40430 B14784.169;44188 B14784.195;44242 B14784.171;38168 B14784.223;43879 B14784.173;38563 B14784.197;43988 B14784.175;39244 B14784.198;44194 B14784.220;40437 B14784.199;44248 B14784.179;45130 B14784.224;45198 B14784.181;45311 B14784.201;45371 B14784.183;45442 B14784.202;45527 B14784.185;45531 B14784.203;45611 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12657 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-75679) 8388608, degreeTerms% "12657 1;12661 -1;22288 -1;25395 -1;28396 -1;32789 -1;23743 -1;32794 -1;33259 -1;38763 -1;32283 -1;35294 -1;38841 -1;39361 -1;43875 -1;43984 -1;44188 -1;44242 -1;28790 -1;35296 -1;38563 -1;43988 -1;33603 -1;39365 -1;40437 -1;44248 -1;40997 -1;41589 -1;45311 -1;45371 -1;45204 -1;45377 -1;45531 -1;45611 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12661 B14784.155;22288 B14784.204;25395 B14784.158;28396 B14784.189;32789 B14784.159;23743 B14784.205;32794 B14784.162;33259 B14784.191;38763 B14784.163;32283 B14784.206;35294 B14784.166;38841 B14784.193;39361 B14784.167;43875 B14784.207;43984 B14784.170;44188 B14784.195;44242 B14784.171;28790 B14784.208;35296 B14784.174;38563 B14784.197;43988 B14784.175;33603 B14784.209;39365 B14784.178;40437 B14784.199;44248 B14784.179;40997 B14784.210;41589 B14784.182;45311 B14784.201;45371 B14784.183;45204 B14784.211;45377 B14784.222;45531 B14784.203;45611 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12657 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-218493) 16777216, degreeTerms% "12657 1;12660 -1;22792 -1;28389 -1;29036 -1;33252 -1;23743 -1;32794 -1;33259 -1;38763 -1;38163 -1;38557 -1;39240 -1;40430 -1;43875 -1;43984 -1;44188 -1;44242 -1;31448 -1;38845 -1;39244 -1;44194 -1;33603 -1;39365 -1;40437 -1;44248 -1;45132 -1;45317 -1;45442 -1;45527 -1;45204 -1;45377 -1;45531 -1;45611 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12660 B14784.155;22792 B14784.212;28389 B14784.160;29036 B14784.190;33252 B14784.161;23743 B14784.205;32794 B14784.162;33259 B14784.191;38763 B14784.163;38163 B14784.213;38557 B14784.168;39240 B14784.194;40430 B14784.169;43875 B14784.207;43984 B14784.170;44188 B14784.195;44242 B14784.171;31448 B14784.214;38845 B14784.219;39244 B14784.198;44194 B14784.220;33603 B14784.209;39365 B14784.178;40437 B14784.199;44248 B14784.179;45132 B14784.215;45317 B14784.221;45442 B14784.202;45527 B14784.185;45204 B14784.211;45377 B14784.222;45531 B14784.203;45611 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12657 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-182451) 16777216, degreeTerms% "12657 1;12659 -1;26754 -1;28788 -1;31447 -1;33599 -1;32283 -1;35294 -1;38841 -1;39361 -1;38163 -1;38557 -1;39240 -1;40430 -1;43875 -1;43984 -1;44188 -1;44242 -1;38881 -1;40993 -1;45130 -1;45198 -1;40997 -1;41589 -1;45311 -1;45371 -1;45132 -1;45317 -1;45442 -1;45527 -1;45204 -1;45377 -1;45531 -1;45611 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12659 B14784.155;26754 B14784.216;28788 B14784.164;31447 B14784.192;33599 B14784.165;32283 B14784.206;35294 B14784.166;38841 B14784.193;39361 B14784.167;38163 B14784.213;38557 B14784.168;39240 B14784.194;40430 B14784.169;43875 B14784.207;43984 B14784.170;44188 B14784.195;44242 B14784.171;38881 B14784.225;40993 B14784.180;45130 B14784.224;45198 B14784.181;40997 B14784.210;41589 B14784.182;45311 B14784.201;45371 B14784.183;45132 B14784.215;45317 B14784.221;45442 B14784.202;45527 B14784.185;45204 B14784.211;45377 B14784.222;45531 B14784.203;45611 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12657 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-735977) 67108864, degreeTerms% "12657 1;12658 -1;26722 -1;32266 -1;38168 -1;43879 -1;28790 -1;35296 -1;38563 -1;43988 -1;31448 -1;38845 -1;39244 -1;44194 -1;33603 -1;39365 -1;40437 -1;44248 -1;38881 -1;40993 -1;45130 -1;45198 -1;40997 -1;41589 -1;45311 -1;45371 -1;45132 -1;45317 -1;45442 -1;45527 -1;45204 -1;45377 -1;45531 -1;45611 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12658 B14784.155;26722 B14784.218;32266 B14784.172;38168 B14784.223;43879 B14784.173;28790 B14784.208;35296 B14784.174;38563 B14784.197;43988 B14784.175;31448 B14784.214;38845 B14784.219;39244 B14784.198;44194 B14784.220;33603 B14784.209;39365 B14784.178;40437 B14784.199;44248 B14784.179;38881 B14784.225;40993 B14784.180;45130 B14784.224;45198 B14784.181;40997 B14784.210;41589 B14784.182;45311 B14784.201;45371 B14784.183;45132 B14784.215;45317 B14784.221;45442 B14784.202;45527 B14784.185;45204 B14784.211;45377 B14784.222;45531 B14784.203;45611 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows14928
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14944

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12664 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-362961) 33554432, degreeTerms% "12664 1;12670 -1;22286 -1;23741 -1;25397 -1;32792 -1;28395 -1;33255 -1;32796 -1;38765 -1;28794 -1;33602 -1;35300 -1;39364 -1;38559 -1;40433 -1;43986 -1;44245 -1;32280 -1;43880 -1;35299 -1;43990 -1;38849 -1;44197 -1;39369 -1;44251 -1;41003 -1;45203 -1;41594 -1;45376 -1;45319 -1;45529 -1;45379 -1;45612 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12670 B14784.155;22286 B14784.156;23741 B14784.157;25397 B14784.158;32792 B14784.159;28395 B14784.160;33255 B14784.161;32796 B14784.162;38765 B14784.163;28794 B14784.164;33602 B14784.165;35300 B14784.166;39364 B14784.167;38559 B14784.168;40433 B14784.169;43986 B14784.170;44245 B14784.171;32280 B14784.172;43880 B14784.173;35299 B14784.174;43990 B14784.175;38849 B14784.219;44197 B14784.220;39369 B14784.178;44251 B14784.179;41003 B14784.180;45203 B14784.181;41594 B14784.230;45376 B14784.183;45319 B14784.221;45529 B14784.185;45379 B14784.222;45612 B14784.187"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12664 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-802109) 33554432, degreeTerms% "12664 1;12669 -1;22775 -1;23741 -1;28392 -1;32792 -1;29027 -1;33255 -1;33257 -1;38765 -1;31438 -1;33602 -1;38844 -1;39364 -1;39224 -1;40433 -1;44191 -1;44245 -1;38153 -1;43880 -1;38560 -1;43990 -1;39241 -1;44197 -1;40434 -1;44251 -1;45138 -1;45203 -1;45316 -1;45376 -1;45443 -1;45529 -1;45532 -1;45612 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12669 B14784.155;22775 B14784.188;23741 B14784.157;28392 B14784.189;32792 B14784.159;29027 B14784.190;33255 B14784.161;33257 B14784.191;38765 B14784.163;31438 B14784.192;33602 B14784.165;38844 B14784.193;39364 B14784.167;39224 B14784.194;40433 B14784.169;44191 B14784.195;44245 B14784.171;38153 B14784.196;43880 B14784.173;38560 B14784.197;43990 B14784.175;39241 B14784.198;44197 B14784.220;40434 B14784.199;44251 B14784.179;45138 B14784.224;45203 B14784.181;45316 B14784.201;45376 B14784.183;45443 B14784.202;45529 B14784.185;45532 B14784.203;45612 B14784.187"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12664 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-141213) 8388608, degreeTerms% "12664 1;12668 -1;22289 -1;25397 -1;28392 -1;32792 -1;23744 -1;32796 -1;33257 -1;38765 -1;32285 -1;35300 -1;38844 -1;39364 -1;43877 -1;43986 -1;44191 -1;44245 -1;28791 -1;35299 -1;38560 -1;43990 -1;33604 -1;39369 -1;40434 -1;44251 -1;41001 -1;41594 -1;45316 -1;45376 -1;45206 -1;45379 -1;45532 -1;45612 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12668 B14784.155;22289 B14784.204;25397 B14784.158;28392 B14784.189;32792 B14784.159;23744 B14784.205;32796 B14784.162;33257 B14784.191;38765 B14784.163;32285 B14784.206;35300 B14784.166;38844 B14784.193;39364 B14784.167;43877 B14784.207;43986 B14784.170;44191 B14784.195;44245 B14784.171;28791 B14784.208;35299 B14784.174;38560 B14784.197;43990 B14784.175;33604 B14784.209;39369 B14784.178;40434 B14784.199;44251 B14784.179;41001 B14784.210;41594 B14784.230;45316 B14784.201;45376 B14784.183;45206 B14784.211;45379 B14784.222;45532 B14784.203;45612 B14784.187"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12664 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1162743) 67108864, degreeTerms% "12664 1;12667 -1;22793 -1;28395 -1;29027 -1;33255 -1;23744 -1;32796 -1;33257 -1;38765 -1;38165 -1;38559 -1;39224 -1;40433 -1;43877 -1;43986 -1;44191 -1;44245 -1;31449 -1;38849 -1;39241 -1;44197 -1;33604 -1;39369 -1;40434 -1;44251 -1;45134 -1;45319 -1;45443 -1;45529 -1;45206 -1;45379 -1;45532 -1;45612 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12667 B14784.155;22793 B14784.212;28395 B14784.160;29027 B14784.190;33255 B14784.161;23744 B14784.205;32796 B14784.162;33257 B14784.191;38765 B14784.163;38165 B14784.213;38559 B14784.168;39224 B14784.194;40433 B14784.169;43877 B14784.207;43986 B14784.170;44191 B14784.195;44245 B14784.171;31449 B14784.214;38849 B14784.219;39241 B14784.198;44197 B14784.220;33604 B14784.209;39369 B14784.178;40434 B14784.199;44251 B14784.179;45134 B14784.215;45319 B14784.221;45443 B14784.202;45529 B14784.185;45206 B14784.211;45379 B14784.222;45532 B14784.203;45612 B14784.187"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12664 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-748969) 67108864, degreeTerms% "12664 1;12666 -1;26756 -1;28794 -1;31438 -1;33602 -1;32285 -1;35300 -1;38844 -1;39364 -1;38165 -1;38559 -1;39224 -1;40433 -1;43877 -1;43986 -1;44191 -1;44245 -1;38890 -1;41003 -1;45138 -1;45203 -1;41001 -1;41594 -1;45316 -1;45376 -1;45134 -1;45319 -1;45443 -1;45529 -1;45206 -1;45379 -1;45532 -1;45612 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12666 B14784.155;26756 B14784.216;28794 B14784.164;31438 B14784.192;33602 B14784.165;32285 B14784.206;35300 B14784.166;38844 B14784.193;39364 B14784.167;38165 B14784.213;38559 B14784.168;39224 B14784.194;40433 B14784.169;43877 B14784.207;43986 B14784.170;44191 B14784.195;44245 B14784.171;38890 B14784.225;41003 B14784.180;45138 B14784.224;45203 B14784.181;41001 B14784.210;41594 B14784.230;45316 B14784.201;45376 B14784.183;45134 B14784.215;45319 B14784.221;45443 B14784.202;45529 B14784.185;45206 B14784.211;45379 B14784.222;45532 B14784.203;45612 B14784.187"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12664 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1535719) 67108864, degreeTerms% "12664 1;12665 -1;26731 -1;32280 -1;38153 -1;43880 -1;28791 -1;35299 -1;38560 -1;43990 -1;31449 -1;38849 -1;39241 -1;44197 -1;33604 -1;39369 -1;40434 -1;44251 -1;38890 -1;41003 -1;45138 -1;45203 -1;41001 -1;41594 -1;45316 -1;45376 -1;45134 -1;45319 -1;45443 -1;45529 -1;45206 -1;45379 -1;45532 -1;45612 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12665 B14784.155;26731 B14784.218;32280 B14784.172;38153 B14784.196;43880 B14784.173;28791 B14784.208;35299 B14784.174;38560 B14784.197;43990 B14784.175;31449 B14784.214;38849 B14784.219;39241 B14784.198;44197 B14784.220;33604 B14784.209;39369 B14784.178;40434 B14784.199;44251 B14784.179;38890 B14784.225;41003 B14784.180;45138 B14784.224;45203 B14784.181;41001 B14784.210;41594 B14784.230;45316 B14784.201;45376 B14784.183;45134 B14784.215;45319 B14784.221;45443 B14784.202;45529 B14784.185;45206 B14784.211;45379 B14784.222;45532 B14784.203;45612 B14784.187"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12671 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-17279) 2097152, degreeTerms% "12671 1;12677 -1;22290 -1;23745 -1;25408 -1;32797 -1;28367 -1;33239 -1;32824 -1;38766 -1;28796 -1;33607 -1;35316 -1;39381 -1;38544 -1;40420 -1;43991 -1;44252 -1;32286 -1;43897 -1;35330 -1;44009 -1;38839 -1;44186 -1;39400 -1;44267 -1;41034 -1;45207 -1;41625 -1;45380 -1;45336 -1;45533 -1;45396 -1;45613 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12677 B14784.155;22290 B14784.156;23745 B14784.157;25408 B14784.158;32797 B14784.159;28367 B14784.160;33239 B14784.161;32824 B14784.162;38766 B14784.163;28796 B14784.164;33607 B14784.165;35316 B14784.166;39381 B14784.167;38544 B14784.168;40420 B14784.169;43991 B14784.170;44252 B14784.171;32286 B14784.172;43897 B14784.173;35330 B14784.174;44009 B14784.175;38839 B14784.176;44186 B14784.177;39400 B14784.178;44267 B14784.179;41034 B14784.180;45207 B14784.181;41625 B14784.182;45380 B14784.183;45336 B14784.221;45533 B14784.185;45396 B14784.222;45613 B14784.187"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12671 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-498415) 67108864, degreeTerms% "12671 1;12676 -1;22794 -1;23745 -1;28427 -1;32797 -1;29014 -1;33239 -1;33277 -1;38766 -1;31452 -1;33607 -1;38850 -1;39381 -1;39231 -1;40420 -1;44198 -1;44252 -1;38176 -1;43897 -1;38582 -1;44009 -1;39201 -1;44186 -1;40445 -1;44267 -1;45140 -1;45207 -1;45320 -1;45380 -1;45444 -1;45533 -1;45546 -1;45613 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12676 B14784.155;22794 B14784.188;23745 B14784.157;28427 B14784.189;32797 B14784.159;29014 B14784.231;33239 B14784.161;33277 B14784.191;38766 B14784.163;31452 B14784.192;33607 B14784.165;38850 B14784.193;39381 B14784.167;39231 B14784.194;40420 B14784.169;44198 B14784.195;44252 B14784.171;38176 B14784.223;43897 B14784.173;38582 B14784.197;44009 B14784.175;39201 B14784.198;44186 B14784.177;40445 B14784.199;44267 B14784.179;45140 B14784.200;45207 B14784.181;45320 B14784.201;45380 B14784.183;45444 B14784.202;45533 B14784.185;45546 B14784.203;45613 B14784.187"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12671 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-731931) 67108864, degreeTerms% "12671 1;12675 -1;22311 -1;25408 -1;28427 -1;32797 -1;23760 -1;32824 -1;33277 -1;38766 -1;32328 -1;35316 -1;38850 -1;39381 -1;43882 -1;43991 -1;44198 -1;44252 -1;28835 -1;35330 -1;38582 -1;44009 -1;33634 -1;39400 -1;40445 -1;44267 -1;41049 -1;41625 -1;45320 -1;45380 -1;45247 -1;45396 -1;45546 -1;45613 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12675 B14784.155;22311 B14784.204;25408 B14784.158;28427 B14784.189;32797 B14784.159;23760 B14784.205;32824 B14784.162;33277 B14784.191;38766 B14784.163;32328 B14784.206;35316 B14784.166;38850 B14784.193;39381 B14784.167;43882 B14784.207;43991 B14784.170;44198 B14784.195;44252 B14784.171;28835 B14784.208;35330 B14784.174;38582 B14784.197;44009 B14784.175;33634 B14784.209;39400 B14784.178;40445 B14784.199;44267 B14784.179;41049 B14784.210;41625 B14784.182;45320 B14784.201;45380 B14784.183;45247 B14784.211;45396 B14784.222;45546 B14784.203;45613 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12671 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-459099) 67108864, degreeTerms% "12671 1;12674 -1;22764 -1;28367 -1;29014 -1;33239 -1;23760 -1;32824 -1;33277 -1;38766 -1;38157 -1;38544 -1;39231 -1;40420 -1;43882 -1;43991 -1;44198 -1;44252 -1;31418 -1;38839 -1;39201 -1;44186 -1;33634 -1;39400 -1;40445 -1;44267 -1;45167 -1;45336 -1;45444 -1;45533 -1;45247 -1;45396 -1;45546 -1;45613 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12674 B14784.155;22764 B14784.212;28367 B14784.160;29014 B14784.231;33239 B14784.161;23760 B14784.205;32824 B14784.162;33277 B14784.191;38766 B14784.163;38157 B14784.213;38544 B14784.168;39231 B14784.194;40420 B14784.169;43882 B14784.207;43991 B14784.170;44198 B14784.195;44252 B14784.171;31418 B14784.214;38839 B14784.176;39201 B14784.198;44186 B14784.177;33634 B14784.209;39400 B14784.178;40445 B14784.199;44267 B14784.179;45167 B14784.215;45336 B14784.221;45444 B14784.202;45533 B14784.185;45247 B14784.211;45396 B14784.222;45546 B14784.203;45613 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12671 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-151453) 16777216, degreeTerms% "12671 1;12673 -1;26758 -1;28796 -1;31452 -1;33607 -1;32328 -1;35316 -1;38850 -1;39381 -1;38157 -1;38544 -1;39231 -1;40420 -1;43882 -1;43991 -1;44198 -1;44252 -1;38909 -1;41034 -1;45140 -1;45207 -1;41049 -1;41625 -1;45320 -1;45380 -1;45167 -1;45336 -1;45444 -1;45533 -1;45247 -1;45396 -1;45546 -1;45613 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12673 B14784.155;26758 B14784.216;28796 B14784.164;31452 B14784.192;33607 B14784.165;32328 B14784.206;35316 B14784.166;38850 B14784.193;39381 B14784.167;38157 B14784.213;38544 B14784.168;39231 B14784.194;40420 B14784.169;43882 B14784.207;43991 B14784.170;44198 B14784.195;44252 B14784.171;38909 B14784.217;41034 B14784.180;45140 B14784.200;45207 B14784.181;41049 B14784.210;41625 B14784.182;45320 B14784.201;45380 B14784.183;45167 B14784.215;45336 B14784.221;45444 B14784.202;45533 B14784.185;45247 B14784.211;45396 B14784.222;45546 B14784.203;45613 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12671 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-29527) 4194304, degreeTerms% "12671 1;12672 -1;26767 -1;32286 -1;38176 -1;43897 -1;28835 -1;35330 -1;38582 -1;44009 -1;31418 -1;38839 -1;39201 -1;44186 -1;33634 -1;39400 -1;40445 -1;44267 -1;38909 -1;41034 -1;45140 -1;45207 -1;41049 -1;41625 -1;45320 -1;45380 -1;45167 -1;45336 -1;45444 -1;45533 -1;45247 -1;45396 -1;45546 -1;45613 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12672 B14784.155;26767 B14784.218;32286 B14784.172;38176 B14784.223;43897 B14784.173;28835 B14784.208;35330 B14784.174;38582 B14784.197;44009 B14784.175;31418 B14784.214;38839 B14784.176;39201 B14784.198;44186 B14784.177;33634 B14784.209;39400 B14784.178;40445 B14784.199;44267 B14784.179;38909 B14784.217;41034 B14784.180;45140 B14784.200;45207 B14784.181;41049 B14784.210;41625 B14784.182;45320 B14784.201;45380 B14784.183;45167 B14784.215;45336 B14784.221;45444 B14784.202;45533 B14784.185;45247 B14784.211;45396 B14784.222;45546 B14784.203;45613 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12678 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1004635) 67108864, degreeTerms% "12678 1;12684 -1;22291 -1;23746 -1;25409 -1;32799 -1;28370 -1;33242 -1;32828 -1;38768 -1;28797 -1;33609 -1;35310 -1;39382 -1;38547 -1;40422 -1;43993 -1;44253 -1;32267 -1;43900 -1;35326 -1;44012 -1;38845 -1;44194 -1;39403 -1;44272 -1;41007 -1;45208 -1;41598 -1;45381 -1;45338 -1;45534 -1;45398 -1;45614 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12684 B14784.155;22291 B14784.156;23746 B14784.157;25409 B14784.158;32799 B14784.159;28370 B14784.160;33242 B14784.161;32828 B14784.162;38768 B14784.163;28797 B14784.164;33609 B14784.165;35310 B14784.166;39382 B14784.167;38547 B14784.168;40422 B14784.169;43993 B14784.170;44253 B14784.171;32267 B14784.172;43900 B14784.173;35326 B14784.174;44012 B14784.175;38845 B14784.176;44194 B14784.177;39403 B14784.178;44272 B14784.179;41007 B14784.180;45208 B14784.181;41598 B14784.182;45381 B14784.183;45338 B14784.221;45534 B14784.185;45398 B14784.222;45614 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12678 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-396729) 33554432, degreeTerms% "12678 1;12683 -1;22795 -1;23746 -1;28429 -1;32799 -1;29022 -1;33242 -1;33283 -1;38768 -1;31453 -1;33609 -1;38851 -1;39382 -1;39233 -1;40422 -1;44199 -1;44253 -1;38178 -1;43900 -1;38587 -1;44012 -1;39210 -1;44194 -1;40451 -1;44272 -1;45141 -1;45208 -1;45321 -1;45381 -1;45445 -1;45534 -1;45549 -1;45614 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12683 B14784.155;22795 B14784.188;23746 B14784.157;28429 B14784.189;32799 B14784.159;29022 B14784.231;33242 B14784.161;33283 B14784.191;38768 B14784.163;31453 B14784.192;33609 B14784.165;38851 B14784.193;39382 B14784.167;39233 B14784.194;40422 B14784.169;44199 B14784.195;44253 B14784.171;38178 B14784.223;43900 B14784.173;38587 B14784.197;44012 B14784.175;39210 B14784.198;44194 B14784.177;40451 B14784.199;44272 B14784.179;45141 B14784.224;45208 B14784.181;45321 B14784.201;45381 B14784.183;45445 B14784.202;45534 B14784.185;45549 B14784.203;45614 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12678 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-660121) 33554432, degreeTerms% "12678 1;12682 -1;22314 -1;25409 -1;28429 -1;32799 -1;23763 -1;32828 -1;33283 -1;38768 -1;32326 -1;35310 -1;38851 -1;39382 -1;43883 -1;43993 -1;44199 -1;44253 -1;28823 -1;35326 -1;38587 -1;44012 -1;33637 -1;39403 -1;40451 -1;44272 -1;41043 -1;41598 -1;45321 -1;45381 -1;45249 -1;45398 -1;45549 -1;45614 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12682 B14784.155;22314 B14784.204;25409 B14784.158;28429 B14784.189;32799 B14784.159;23763 B14784.205;32828 B14784.162;33283 B14784.191;38768 B14784.163;32326 B14784.206;35310 B14784.166;38851 B14784.193;39382 B14784.167;43883 B14784.207;43993 B14784.170;44199 B14784.195;44253 B14784.171;28823 B14784.208;35326 B14784.174;38587 B14784.197;44012 B14784.175;33637 B14784.209;39403 B14784.178;40451 B14784.199;44272 B14784.179;41043 B14784.210;41598 B14784.182;45321 B14784.201;45381 B14784.183;45249 B14784.211;45398 B14784.222;45549 B14784.203;45614 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12678 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-303957) 33554432, degreeTerms% "12678 1;12681 -1;22771 -1;28370 -1;29022 -1;33242 -1;23763 -1;32828 -1;33283 -1;38768 -1;38159 -1;38547 -1;39233 -1;40422 -1;43883 -1;43993 -1;44199 -1;44253 -1;31424 -1;38845 -1;39210 -1;44194 -1;33637 -1;39403 -1;40451 -1;44272 -1;45153 -1;45338 -1;45445 -1;45534 -1;45249 -1;45398 -1;45549 -1;45614 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12681 B14784.155;22771 B14784.212;28370 B14784.160;29022 B14784.231;33242 B14784.161;23763 B14784.205;32828 B14784.162;33283 B14784.191;38768 B14784.163;38159 B14784.213;38547 B14784.168;39233 B14784.194;40422 B14784.169;43883 B14784.207;43993 B14784.170;44199 B14784.195;44253 B14784.171;31424 B14784.214;38845 B14784.176;39210 B14784.198;44194 B14784.177;33637 B14784.209;39403 B14784.178;40451 B14784.199;44272 B14784.179;45153 B14784.215;45338 B14784.221;45445 B14784.202;45534 B14784.185;45249 B14784.211;45398 B14784.222;45549 B14784.203;45614 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows14944
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14960

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12678 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-358147) 33554432, degreeTerms% "12678 1;12680 -1;26759 -1;28797 -1;31453 -1;33609 -1;32326 -1;35310 -1;38851 -1;39382 -1;38159 -1;38547 -1;39233 -1;40422 -1;43883 -1;43993 -1;44199 -1;44253 -1;38884 -1;41007 -1;45141 -1;45208 -1;41043 -1;41598 -1;45321 -1;45381 -1;45153 -1;45338 -1;45445 -1;45534 -1;45249 -1;45398 -1;45549 -1;45614 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12680 B14784.155;26759 B14784.216;28797 B14784.164;31453 B14784.192;33609 B14784.165;32326 B14784.206;35310 B14784.166;38851 B14784.193;39382 B14784.167;38159 B14784.213;38547 B14784.168;39233 B14784.194;40422 B14784.169;43883 B14784.207;43993 B14784.170;44199 B14784.195;44253 B14784.171;38884 B14784.225;41007 B14784.180;45141 B14784.224;45208 B14784.181;41043 B14784.210;41598 B14784.182;45321 B14784.201;45381 B14784.183;45153 B14784.215;45338 B14784.221;45445 B14784.202;45534 B14784.185;45249 B14784.211;45398 B14784.222;45549 B14784.203;45614 B14784.187"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12678 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-619297) 67108864, degreeTerms% "12678 1;12679 -1;26725 -1;32267 -1;38178 -1;43900 -1;28823 -1;35326 -1;38587 -1;44012 -1;31424 -1;38845 -1;39210 -1;44194 -1;33637 -1;39403 -1;40451 -1;44272 -1;38884 -1;41007 -1;45141 -1;45208 -1;41043 -1;41598 -1;45321 -1;45381 -1;45153 -1;45338 -1;45445 -1;45534 -1;45249 -1;45398 -1;45549 -1;45614 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12679 B14784.155;26725 B14784.218;32267 B14784.172;38178 B14784.223;43900 B14784.173;28823 B14784.208;35326 B14784.174;38587 B14784.197;44012 B14784.175;31424 B14784.214;38845 B14784.176;39210 B14784.198;44194 B14784.177;33637 B14784.209;39403 B14784.178;40451 B14784.199;44272 B14784.179;38884 B14784.225;41007 B14784.180;45141 B14784.224;45208 B14784.181;41043 B14784.210;41598 B14784.182;45321 B14784.201;45381 B14784.183;45153 B14784.215;45338 B14784.221;45445 B14784.202;45534 B14784.185;45249 B14784.211;45398 B14784.222;45549 B14784.203;45614 B14784.187"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12685 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1974645) 67108864, degreeTerms% "12685 1;12688 -1;22293 -1;23747 -1;25411 -1;32800 -2;28375 -1;33243 -1;38769 -1;28802 -1;33610 -1;35319 -2;39383 -2;38548 -1;40423 -1;43994 -2;44254 -2;32293 -1;43884 -1;38843 -1;44190 -1;41036 -1;45212 -1;41626 -1;45384 -2;45324 -1;45535 -1;45615 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12688 B14784.229;22293 B14784.156;23747 B14784.157;25411 B14784.158;32800 B14784.159;28375 B14784.160;33243 B14784.161;32800 B14784.162;38769 B14784.163;28802 B14784.164;33610 B14784.165;35319 B14784.166;39383 B14784.167;38548 B14784.168;40423 B14784.169;43994 B14784.170;44254 B14784.171;32293 B14784.172;43884 B14784.173;35319 B14784.174;43994 B14784.175;38843 B14784.176;44190 B14784.177;39383 B14784.178;44254 B14784.179;41036 B14784.180;45212 B14784.181;41626 B14784.182;45384 B14784.183;45324 B14784.221;45535 B14784.185;45384 B14784.222;45615 B14784.187"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12685 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-779835) 16777216, degreeTerms% "12685 1;12687 -1;22768 -1;23747 -1;28375 -1;32800 -1;29017 -1;33243 -2;38769 -1;31422 -1;33610 -1;38843 -1;39383 -1;39204 -2;40423 -2;44190 -2;44254 -2;38160 -1;43884 -1;38548 -1;43994 -1;45145 -1;45212 -1;45324 -1;45384 -1;45446 -1;45535 -2;45615 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12687 B14784.229;22768 B14784.188;23747 B14784.157;28375 B14784.189;32800 B14784.159;29017 B14784.190;33243 B14784.161;33243 B14784.191;38769 B14784.163;31422 B14784.192;33610 B14784.165;38843 B14784.226;39383 B14784.167;39204 B14784.194;40423 B14784.169;44190 B14784.227;44254 B14784.171;38160 B14784.223;43884 B14784.173;38548 B14784.197;43994 B14784.175;39204 B14784.198;44190 B14784.177;40423 B14784.199;44254 B14784.179;45145 B14784.200;45212 B14784.181;45324 B14784.201;45384 B14784.183;45446 B14784.202;45535 B14784.185;45535 B14784.203;45615 B14784.187"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12685 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1974645) 67108864, degreeTerms% "12685 1;12688 -1;22293 -1;25411 -1;28375 -1;32800 -2;23747 -1;33243 -1;38769 -1;32293 -1;35319 -2;38843 -1;39383 -2;43884 -1;43994 -2;44190 -1;44254 -2;28802 -1;38548 -1;33610 -1;40423 -1;41036 -1;41626 -1;45324 -1;45384 -2;45212 -1;45535 -1;45615 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12688 B14784.229;22293 B14784.156;23747 B14784.157;25411 B14784.158;32800 B14784.159;28375 B14784.160;33243 B14784.161;32800 B14784.162;38769 B14784.163;28802 B14784.164;33610 B14784.165;35319 B14784.166;39383 B14784.167;38548 B14784.168;40423 B14784.169;43994 B14784.170;44254 B14784.171;32293 B14784.172;43884 B14784.173;35319 B14784.174;43994 B14784.175;38843 B14784.176;44190 B14784.177;39383 B14784.178;44254 B14784.179;41036 B14784.180;45212 B14784.181;41626 B14784.182;45384 B14784.183;45324 B14784.221;45535 B14784.185;45384 B14784.222;45615 B14784.187"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12685 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-779835) 16777216, degreeTerms% "12685 1;12687 -1;22768 -1;28375 -1;29017 -1;33243 -2;23747 -1;32800 -1;38769 -1;38160 -1;38548 -1;39204 -2;40423 -2;43884 -1;43994 -1;44190 -2;44254 -2;31422 -1;38843 -1;33610 -1;39383 -1;45145 -1;45324 -1;45446 -1;45535 -2;45212 -1;45384 -1;45615 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12687 B14784.229;22768 B14784.188;23747 B14784.157;28375 B14784.189;32800 B14784.159;29017 B14784.190;33243 B14784.161;33243 B14784.191;38769 B14784.163;31422 B14784.192;33610 B14784.165;38843 B14784.226;39383 B14784.167;39204 B14784.194;40423 B14784.169;44190 B14784.227;44254 B14784.171;38160 B14784.223;43884 B14784.173;38548 B14784.197;43994 B14784.175;39204 B14784.198;44190 B14784.177;40423 B14784.199;44254 B14784.179;45145 B14784.200;45212 B14784.181;45324 B14784.201;45384 B14784.183;45446 B14784.202;45535 B14784.185;45535 B14784.203;45615 B14784.187"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12685 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1782081) 33554432, degreeTerms% "12685 1;12686 -1;26760 -1;28802 -1;31422 -1;33610 -1;32293 -1;35319 -1;38843 -1;39383 -1;38160 -1;38548 -1;39204 -1;40423 -1;43884 -1;43994 -1;44190 -1;44254 -1;38910 -1;41036 -2;45145 -2;45212 -2;41626 -1;45324 -2;45384 -2;45446 -1;45535 -2;45615 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12686 B14784.229;26760 B14784.216;28802 B14784.164;31422 B14784.192;33610 B14784.165;32293 B14784.206;35319 B14784.166;38843 B14784.226;39383 B14784.167;38160 B14784.213;38548 B14784.168;39204 B14784.194;40423 B14784.169;43884 B14784.207;43994 B14784.170;44190 B14784.227;44254 B14784.171;38910 B14784.217;41036 B14784.180;45145 B14784.200;45212 B14784.181;41036 B14784.210;41626 B14784.182;45324 B14784.201;45384 B14784.183;45145 B14784.228;45324 B14784.221;45446 B14784.202;45535 B14784.185;45212 B14784.211;45384 B14784.222;45535 B14784.203;45615 B14784.187"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12685 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1782081) 33554432, degreeTerms% "12685 1;12686 -1;26760 -1;32293 -1;38160 -1;43884 -1;28802 -1;35319 -1;38548 -1;43994 -1;31422 -1;38843 -1;39204 -1;44190 -1;33610 -1;39383 -1;40423 -1;44254 -1;38910 -1;41036 -2;45145 -2;45212 -2;41626 -1;45324 -2;45384 -2;45446 -1;45535 -2;45615 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12686 B14784.229;26760 B14784.216;28802 B14784.164;31422 B14784.192;33610 B14784.165;32293 B14784.206;35319 B14784.166;38843 B14784.226;39383 B14784.167;38160 B14784.213;38548 B14784.168;39204 B14784.194;40423 B14784.169;43884 B14784.207;43994 B14784.170;44190 B14784.227;44254 B14784.171;38910 B14784.217;41036 B14784.180;45145 B14784.200;45212 B14784.181;41036 B14784.210;41626 B14784.182;45324 B14784.201;45384 B14784.183;45145 B14784.228;45324 B14784.221;45446 B14784.202;45535 B14784.185;45212 B14784.211;45384 B14784.222;45535 B14784.203;45615 B14784.187"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12689 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1378355) 67108864, degreeTerms% "12689 1;12695 -1;22294 -1;23748 -1;25414 -1;32802 -1;28376 -1;33245 -1;32830 -1;38771 -1;28803 -1;33612 -1;35324 -1;39385 -1;38549 -1;40424 -1;43995 -1;44255 -1;32289 -1;43901 -1;35332 -1;44014 -1;38848 -1;44196 -1;39407 -1;44275 -1;41041 -1;45213 -1;41630 -1;45385 -1;45339 -1;45536 -1;45399 -1;45616 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12695 B14784.155;22294 B14784.156;23748 B14784.157;25414 B14784.158;32802 B14784.159;28376 B14784.160;33245 B14784.161;32830 B14784.162;38771 B14784.163;28803 B14784.164;33612 B14784.165;35324 B14784.166;39385 B14784.167;38549 B14784.168;40424 B14784.169;43995 B14784.170;44255 B14784.171;32289 B14784.172;43901 B14784.173;35332 B14784.174;44014 B14784.175;38848 B14784.176;44196 B14784.177;39407 B14784.178;44275 B14784.179;41041 B14784.180;45213 B14784.181;41630 B14784.182;45385 B14784.183;45339 B14784.221;45536 B14784.185;45399 B14784.222;45616 B14784.187"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12689 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-398611) 16777216, degreeTerms% "12689 1;12694 -1;22776 -1;23748 -1;28420 -1;32802 -1;29018 -1;33245 -1;33281 -1;38771 -1;31439 -1;33612 -1;38853 -1;39385 -1;39223 -1;40424 -1;44201 -1;44255 -1;38155 -1;43901 -1;38584 -1;44014 -1;39207 -1;44196 -1;40448 -1;44275 -1;45146 -1;45213 -1;45325 -1;45385 -1;45447 -1;45536 -1;45550 -1;45616 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12694 B14784.155;22776 B14784.188;23748 B14784.157;28420 B14784.189;32802 B14784.159;29018 B14784.231;33245 B14784.161;33281 B14784.191;38771 B14784.163;31439 B14784.192;33612 B14784.165;38853 B14784.193;39385 B14784.167;39223 B14784.194;40424 B14784.169;44201 B14784.195;44255 B14784.171;38155 B14784.196;43901 B14784.173;38584 B14784.197;44014 B14784.175;39207 B14784.198;44196 B14784.177;40448 B14784.199;44275 B14784.179;45146 B14784.200;45213 B14784.181;45325 B14784.201;45385 B14784.183;45447 B14784.202;45536 B14784.185;45550 B14784.203;45616 B14784.187"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12689 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-595061) 16777216, degreeTerms% "12689 1;12693 -1;22315 -1;25414 -1;28420 -1;32802 -1;23764 -1;32830 -1;33281 -1;38771 -1;32329 -1;35324 -1;38853 -1;39385 -1;43885 -1;43995 -1;44201 -1;44255 -1;28828 -1;35332 -1;38584 -1;44014 -1;33638 -1;39407 -1;40448 -1;44275 -1;41052 -1;41630 -1;45325 -1;45385 -1;45251 -1;45399 -1;45550 -1;45616 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12693 B14784.155;22315 B14784.204;25414 B14784.158;28420 B14784.189;32802 B14784.159;23764 B14784.205;32830 B14784.162;33281 B14784.191;38771 B14784.163;32329 B14784.206;35324 B14784.166;38853 B14784.193;39385 B14784.167;43885 B14784.207;43995 B14784.170;44201 B14784.195;44255 B14784.171;28828 B14784.208;35332 B14784.174;38584 B14784.197;44014 B14784.175;33638 B14784.209;39407 B14784.178;40448 B14784.199;44275 B14784.179;41052 B14784.210;41630 B14784.182;45325 B14784.201;45385 B14784.183;45251 B14784.211;45399 B14784.222;45550 B14784.203;45616 B14784.187"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12689 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1658315) 67108864, degreeTerms% "12689 1;12692 -1;22772 -1;28376 -1;29018 -1;33245 -1;23764 -1;32830 -1;33281 -1;38771 -1;38161 -1;38549 -1;39223 -1;40424 -1;43885 -1;43995 -1;44201 -1;44255 -1;31425 -1;38848 -1;39207 -1;44196 -1;33638 -1;39407 -1;40448 -1;44275 -1;45163 -1;45339 -1;45447 -1;45536 -1;45251 -1;45399 -1;45550 -1;45616 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12692 B14784.155;22772 B14784.212;28376 B14784.160;29018 B14784.231;33245 B14784.161;23764 B14784.205;32830 B14784.162;33281 B14784.191;38771 B14784.163;38161 B14784.213;38549 B14784.168;39223 B14784.194;40424 B14784.169;43885 B14784.207;43995 B14784.170;44201 B14784.195;44255 B14784.171;31425 B14784.214;38848 B14784.176;39207 B14784.198;44196 B14784.177;33638 B14784.209;39407 B14784.178;40448 B14784.199;44275 B14784.179;45163 B14784.215;45339 B14784.221;45447 B14784.202;45536 B14784.185;45251 B14784.211;45399 B14784.222;45550 B14784.203;45616 B14784.187"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12689 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1083939) 67108864, degreeTerms% "12689 1;12691 -1;26761 -1;28803 -1;31439 -1;33612 -1;32329 -1;35324 -1;38853 -1;39385 -1;38161 -1;38549 -1;39223 -1;40424 -1;43885 -1;43995 -1;44201 -1;44255 -1;38893 -1;41041 -1;45146 -1;45213 -1;41052 -1;41630 -1;45325 -1;45385 -1;45163 -1;45339 -1;45447 -1;45536 -1;45251 -1;45399 -1;45550 -1;45616 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12691 B14784.155;26761 B14784.216;28803 B14784.164;31439 B14784.192;33612 B14784.165;32329 B14784.206;35324 B14784.166;38853 B14784.193;39385 B14784.167;38161 B14784.213;38549 B14784.168;39223 B14784.194;40424 B14784.169;43885 B14784.207;43995 B14784.170;44201 B14784.195;44255 B14784.171;38893 B14784.225;41041 B14784.180;45146 B14784.200;45213 B14784.181;41052 B14784.210;41630 B14784.182;45325 B14784.201;45385 B14784.183;45163 B14784.215;45339 B14784.221;45447 B14784.202;45536 B14784.185;45251 B14784.211;45399 B14784.222;45550 B14784.203;45616 B14784.187"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12689 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3929589) 67108864, degreeTerms% "12689 1;12690 -1;26734 -1;32289 -1;38155 -1;43901 -1;28828 -1;35332 -1;38584 -1;44014 -1;31425 -1;38848 -1;39207 -1;44196 -1;33638 -1;39407 -1;40448 -1;44275 -1;38893 -1;41041 -1;45146 -1;45213 -1;41052 -1;41630 -1;45325 -1;45385 -1;45163 -1;45339 -1;45447 -1;45536 -1;45251 -1;45399 -1;45550 -1;45616 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12690 B14784.155;26734 B14784.218;32289 B14784.172;38155 B14784.196;43901 B14784.173;28828 B14784.208;35332 B14784.174;38584 B14784.197;44014 B14784.175;31425 B14784.214;38848 B14784.176;39207 B14784.198;44196 B14784.177;33638 B14784.209;39407 B14784.178;40448 B14784.199;44275 B14784.179;38893 B14784.225;41041 B14784.180;45146 B14784.200;45213 B14784.181;41052 B14784.210;41630 B14784.182;45325 B14784.201;45385 B14784.183;45163 B14784.215;45339 B14784.221;45447 B14784.202;45536 B14784.185;45251 B14784.211;45399 B14784.222;45550 B14784.203;45616 B14784.187"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12696 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-173463) 4194304, degreeTerms% "12696 1;12702 -1;22296 -1;23750 -1;25412 -1;32804 -1;28377 -1;33249 -1;32817 -1;38773 -1;28799 -1;33613 -1;35318 -1;39386 -1;38553 -1;40427 -1;43998 -1;44258 -1;32292 -1;43891 -1;35312 -1;44003 -1;38844 -1;44191 -1;39392 -1;44261 -1;41035 -1;45214 -1;41601 -1;45386 -1;45331 -1;45538 -1;45391 -1;45617 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12702 B14784.155;22296 B14784.156;23750 B14784.157;25412 B14784.158;32804 B14784.159;28377 B14784.160;33249 B14784.161;32817 B14784.162;38773 B14784.163;28799 B14784.164;33613 B14784.165;35318 B14784.166;39386 B14784.167;38553 B14784.168;40427 B14784.169;43998 B14784.170;44258 B14784.171;32292 B14784.172;43891 B14784.173;35312 B14784.174;44003 B14784.175;38844 B14784.176;44191 B14784.177;39392 B14784.178;44261 B14784.179;41035 B14784.180;45214 B14784.181;41601 B14784.230;45386 B14784.183;45331 B14784.221;45538 B14784.185;45391 B14784.222;45617 B14784.187"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12696 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2739667) 67108864, degreeTerms% "12696 1;12701 -1;22797 -1;23750 -1;28402 -1;32804 -1;29021 -1;33249 -1;33270 -1;38773 -1;31454 -1;33613 -1;38854 -1;39386 -1;39237 -1;40427 -1;44204 -1;44258 -1;38171 -1;43891 -1;38575 -1;44003 -1;39206 -1;44191 -1;40440 -1;44261 -1;45147 -1;45214 -1;45326 -1;45386 -1;45448 -1;45538 -1;45541 -1;45617 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12701 B14784.155;22797 B14784.188;23750 B14784.157;28402 B14784.189;32804 B14784.159;29021 B14784.231;33249 B14784.161;33270 B14784.191;38773 B14784.163;31454 B14784.192;33613 B14784.165;38854 B14784.193;39386 B14784.167;39237 B14784.194;40427 B14784.169;44204 B14784.195;44258 B14784.171;38171 B14784.223;43891 B14784.173;38575 B14784.197;44003 B14784.175;39206 B14784.198;44191 B14784.177;40440 B14784.199;44261 B14784.179;45147 B14784.200;45214 B14784.181;45326 B14784.201;45386 B14784.183;45448 B14784.202;45538 B14784.185;45541 B14784.203;45617 B14784.187"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows14960
end
