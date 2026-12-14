module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14016
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P043
public import ENReplay.Keys.P047
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P058
public import ENReplay.Keys.P062
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14144

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03423 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3460195) 67108864, degreeTerms% "03423 1;03426 -1;09070 -1;14004 -1;10860 -1;15005 -1;10819 -1;15028 -1;11712 -1;15378 -1;13437 -1;15475 -1;14216 -1;15615 -1;14144 -1;15597 -1;14448 -1;15767 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03426 B14016.2;09070 B14016.253;10819 B14016.248;10860 B14016.257;11712 B14016.164;13437 B14016.173;14144 B14016.165;14216 B14016.170;14448 B14016.166;14004 B14016.256;15028 B14016.246;15005 B14016.239;15378 B14016.252;15475 B14016.155;15597 B14016.156;15615 B14016.157;15767 B14016.158"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12049 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-149905) 8388608, degreeTerms% "12049 1;12055 -1;21577 -1;23287 -1;23293 -1;30946 -1;23333 -1;31025 -1;31032 -1;37932 -1;23338 -1;31028 -1;31034 -1;37934 -1;31156 -1;38033 -1;38037 -1;43686 -1;43761 -1;43880 -1;43887 -1;44162 -1;43936 -1;44195 -1;44202 -1;44273 -1;43940 -1;44197 -1;44204 -1;44274 -1;44326 -1;44446 -1;44451 -1;44558 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12055 B14016.174;21577 B14016.175;23287 B14016.176;23293 B14016.177;30946 B14016.178;23333 B14016.179;31025 B14016.180;31032 B14016.181;37932 B14016.182;23338 B14016.183;31028 B14016.184;31034 B14016.185;37934 B14016.186;31156 B14016.187;38033 B14016.188;38037 B14016.189;43686 B14016.190;43761 B14016.191;43880 B14016.192;43887 B14016.193;44162 B14016.194;43936 B14016.195;44195 B14016.196;44202 B14016.197;44273 B14016.198;43940 B14016.199;44197 B14016.200;44204 B14016.201;44274 B14016.202;44326 B14016.203;44446 B14016.204;44451 B14016.205;44558 B14016.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12049 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-588357) 8388608, degreeTerms% "12049 1;12054 -1;21995 -1;23287 -1;25343 -1;30946 -1;28205 -1;31025 -1;35173 -1;37932 -1;28210 -1;31028 -1;35180 -1;37934 -1;37880 -1;38033 -1;43663 -1;43686 -1;32441 -1;43880 -1;35484 -1;44162 -1;40926 -1;44195 -1;41506 -1;44273 -1;40930 -1;44197 -1;41525 -1;44274 -1;44374 -1;44446 -1;44503 -1;44558 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12054 B14016.174;21995 B14016.207;23287 B14016.176;25343 B14016.208;30946 B14016.178;28205 B14016.209;31025 B14016.180;35173 B14016.258;37932 B14016.182;28210 B14016.211;31028 B14016.184;35180 B14016.212;37934 B14016.186;37880 B14016.213;38033 B14016.188;43663 B14016.214;43686 B14016.190;32441 B14016.215;43880 B14016.192;35484 B14016.259;44162 B14016.194;40926 B14016.217;44195 B14016.196;41506 B14016.260;44273 B14016.198;40930 B14016.219;44197 B14016.200;41525 B14016.220;44274 B14016.202;44374 B14016.221;44446 B14016.204;44503 B14016.222;44558 B14016.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12049 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1105329) 16777216, degreeTerms% "12049 1;12053 -1;22007 -1;23293 -1;25343 -1;30946 -1;28198 -1;31032 -1;35173 -1;37932 -1;28225 -1;31034 -1;35180 -1;37934 -1;37884 -1;38037 -1;43663 -1;43686 -1;32435 -1;43887 -1;35484 -1;44162 -1;40919 -1;44202 -1;41506 -1;44273 -1;40935 -1;44204 -1;41525 -1;44274 -1;44379 -1;44451 -1;44503 -1;44558 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12053 B14016.174;22007 B14016.223;23293 B14016.177;25343 B14016.208;30946 B14016.178;28198 B14016.224;31032 B14016.181;35173 B14016.258;37932 B14016.182;28225 B14016.225;31034 B14016.185;35180 B14016.212;37934 B14016.186;37884 B14016.226;38037 B14016.189;43663 B14016.214;43686 B14016.190;32435 B14016.227;43887 B14016.193;35484 B14016.259;44162 B14016.194;40919 B14016.243;44202 B14016.197;41506 B14016.260;44273 B14016.198;40935 B14016.229;44204 B14016.201;41525 B14016.220;44274 B14016.202;44379 B14016.230;44451 B14016.205;44503 B14016.222;44558 B14016.206"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12049 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2426899) 67108864, degreeTerms% "12049 1;12052 -1;22583 -1;23333 -1;28205 -1;31025 -1;28198 -1;31032 -1;35173 -1;37932 -1;30753 -1;31156 -1;37880 -1;38033 -1;37884 -1;38037 -1;43663 -1;43686 -1;38362 -1;43936 -1;40926 -1;44195 -1;40919 -1;44202 -1;41506 -1;44273 -1;44301 -1;44326 -1;44374 -1;44446 -1;44379 -1;44451 -1;44503 -1;44558 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12052 B14016.174;22583 B14016.261;23333 B14016.179;28205 B14016.209;31025 B14016.180;28198 B14016.224;31032 B14016.181;35173 B14016.258;37932 B14016.182;30753 B14016.233;31156 B14016.187;37880 B14016.213;38033 B14016.188;37884 B14016.226;38037 B14016.189;43663 B14016.214;43686 B14016.190;38362 B14016.262;43936 B14016.195;40926 B14016.217;44195 B14016.196;40919 B14016.243;44202 B14016.197;41506 B14016.260;44273 B14016.198;44301 B14016.235;44326 B14016.203;44374 B14016.221;44446 B14016.204;44379 B14016.230;44451 B14016.205;44503 B14016.222;44558 B14016.206"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12049 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1327271) 33554432, degreeTerms% "12049 1;12051 -1;22604 -1;23338 -1;28210 -1;31028 -1;28225 -1;31034 -1;35180 -1;37934 -1;30753 -1;31156 -1;37880 -1;38033 -1;37884 -1;38037 -1;43663 -1;43686 -1;38392 -1;43940 -1;40930 -1;44197 -1;40935 -1;44204 -1;41525 -1;44274 -1;44301 -1;44326 -1;44374 -1;44446 -1;44379 -1;44451 -1;44503 -1;44558 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12051 B14016.174;22604 B14016.254;23338 B14016.183;28210 B14016.211;31028 B14016.184;28225 B14016.225;31034 B14016.185;35180 B14016.212;37934 B14016.186;30753 B14016.233;31156 B14016.187;37880 B14016.213;38033 B14016.188;37884 B14016.226;38037 B14016.189;43663 B14016.214;43686 B14016.190;38392 B14016.237;43940 B14016.199;40930 B14016.219;44197 B14016.200;40935 B14016.229;44204 B14016.201;41525 B14016.220;44274 B14016.202;44301 B14016.235;44326 B14016.203;44374 B14016.221;44446 B14016.204;44379 B14016.230;44451 B14016.205;44503 B14016.222;44558 B14016.206"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12049 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1998505) 16777216, degreeTerms% "12049 1;12050 -1;30885 -1;43761 -1;32441 -1;43880 -1;32435 -1;43887 -1;35484 -1;44162 -1;38362 -1;43936 -1;40926 -1;44195 -1;40919 -1;44202 -1;41506 -1;44273 -1;38392 -1;43940 -1;40930 -1;44197 -1;40935 -1;44204 -1;41525 -1;44274 -1;44301 -1;44326 -1;44374 -1;44446 -1;44379 -1;44451 -1;44503 -1;44558 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12050 B14016.174;30885 B14016.263;43761 B14016.191;32441 B14016.215;43880 B14016.192;32435 B14016.227;43887 B14016.193;35484 B14016.259;44162 B14016.194;38362 B14016.262;43936 B14016.195;40926 B14016.217;44195 B14016.196;40919 B14016.243;44202 B14016.197;41506 B14016.260;44273 B14016.198;38392 B14016.237;43940 B14016.199;40930 B14016.219;44197 B14016.200;40935 B14016.229;44204 B14016.201;41525 B14016.220;44274 B14016.202;44301 B14016.235;44326 B14016.203;44374 B14016.221;44446 B14016.204;44379 B14016.230;44451 B14016.205;44503 B14016.222;44558 B14016.206"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03493 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2645633) 67108864, degreeTerms% "03493 1;03494 -1;12061 -1;13187 -1;13342 -1;14590 -1;13912 -2;14991 -2;15090 -2;15390 -2;15444 -1;15628 -1;15689 -1;15790 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03494 B14016.2;12061 B14016.143;13187 B14016.144;13342 B14016.145;14590 B14016.146;13912 B14016.147;14991 B14016.148;15090 B14016.149;15390 B14016.150;13912 B14016.151;14991 B14016.152;15090 B14016.153;15390 B14016.154;15444 B14016.264;15628 B14016.156;15689 B14016.157;15790 B14016.158"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03493 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3843857) 67108864, degreeTerms% "03493 1;03504 -1;06937 -1;13187 -1;08219 -1;14590 -1;10846 -2;14991 -2;11744 -2;15390 -2;14229 -1;15628 -1;14476 -1;15790 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03504 B14016.2;06937 B14016.159;08219 B14016.160;10846 B14016.161;11744 B14016.162;10846 B14016.163;11744 B14016.164;14229 B14016.165;14476 B14016.166;13187 B14016.144;14590 B14016.146;14991 B14016.148;15390 B14016.150;14991 B14016.152;15390 B14016.154;15628 B14016.156;15790 B14016.158"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03493 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-48501) 4194304, degreeTerms% "03493 1;03500 -1;07001 -1;13342 -1;08219 -1;14590 -1;10912 -2;15090 -2;11744 -2;15390 -2;14289 -1;15689 -1;14476 -1;15790 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03500 B14016.2;07001 B14016.167;08219 B14016.160;10912 B14016.241;11744 B14016.162;10912 B14016.257;11744 B14016.164;14289 B14016.170;14476 B14016.166;13342 B14016.145;14590 B14016.146;15090 B14016.149;15390 B14016.150;15090 B14016.153;15390 B14016.154;15689 B14016.157;15790 B14016.158"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03493 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-966705) 67108864, degreeTerms% "03493 1;03496 -1;08997 -1;13912 -1;10846 -1;14991 -1;10912 -1;15090 -1;11744 -1;15390 -1;13412 -1;15444 -1;14229 -1;15628 -1;14289 -1;15689 -1;14476 -1;15790 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03496 B14016.171;08997 B14016.172;10846 B14016.161;10912 B14016.241;11744 B14016.162;13412 B14016.265;14229 B14016.165;14289 B14016.170;14476 B14016.166;13912 B14016.147;14991 B14016.148;15090 B14016.149;15390 B14016.150;15444 B14016.264;15628 B14016.156;15689 B14016.157;15790 B14016.158"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-966705) 67108864, degreeTerms% "03493 1;03496 -1;08997 -1;13912 -1;10846 -1;14991 -1;10912 -1;15090 -1;11744 -1;15390 -1;13412 -1;15444 -1;14229 -1;15628 -1;14289 -1;15689 -1;14476 -1;15790 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12056 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-300187) 67108864, degreeTerms% "12056 1;12061 -1;21578 -1;23288 -1;23296 -1;30948 -1;23334 -2;31026 -2;31037 -2;37936 -2;31154 -1;38032 -1;38040 -1;43687 -1;43762 -1;43881 -1;43889 -1;44163 -1;43937 -2;44196 -2;44206 -2;44275 -2;44324 -1;44447 -1;44453 -1;44559 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12061 B14016.174;21578 B14016.175;23288 B14016.176;23296 B14016.177;30948 B14016.178;23334 B14016.179;31026 B14016.180;31037 B14016.181;37936 B14016.182;23334 B14016.183;31026 B14016.184;31037 B14016.185;37936 B14016.186;31154 B14016.187;38032 B14016.188;38040 B14016.189;43687 B14016.190;43762 B14016.191;43881 B14016.192;43889 B14016.193;44163 B14016.194;43937 B14016.195;44196 B14016.196;44206 B14016.197;44275 B14016.198;43937 B14016.199;44196 B14016.200;44206 B14016.201;44275 B14016.202;44324 B14016.203;44447 B14016.204;44453 B14016.205;44559 B14016.206"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12056 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-216533) 16777216, degreeTerms% "12056 1;12060 -1;21996 -1;23288 -1;25346 -1;30948 -1;28206 -2;31026 -2;35181 -2;37936 -2;37879 -1;38032 -1;43664 -1;43687 -1;32443 -1;43881 -1;35493 -1;44163 -1;40928 -2;44196 -2;41527 -2;44275 -2;44375 -1;44447 -1;44504 -1;44559 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12060 B14016.174;21996 B14016.207;23288 B14016.176;25346 B14016.208;30948 B14016.178;28206 B14016.209;31026 B14016.180;35181 B14016.210;37936 B14016.182;28206 B14016.211;31026 B14016.184;35181 B14016.212;37936 B14016.186;37879 B14016.213;38032 B14016.188;43664 B14016.214;43687 B14016.190;32443 B14016.215;43881 B14016.192;35493 B14016.216;44163 B14016.194;40928 B14016.217;44196 B14016.196;41527 B14016.218;44275 B14016.198;40928 B14016.219;44196 B14016.200;41527 B14016.220;44275 B14016.202;44375 B14016.221;44447 B14016.204;44504 B14016.222;44559 B14016.206"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12056 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-602681) 33554432, degreeTerms% "12056 1;12059 -1;22020 -1;23296 -1;25346 -1;30948 -1;28243 -2;31037 -2;35181 -2;37936 -2;37887 -1;38040 -1;43664 -1;43687 -1;32464 -1;43889 -1;35493 -1;44163 -1;40945 -2;44206 -2;41527 -2;44275 -2;44381 -1;44453 -1;44504 -1;44559 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12059 B14016.174;22020 B14016.223;23296 B14016.177;25346 B14016.208;30948 B14016.178;28243 B14016.224;31037 B14016.181;35181 B14016.210;37936 B14016.182;28243 B14016.225;31037 B14016.185;35181 B14016.212;37936 B14016.186;37887 B14016.226;38040 B14016.189;43664 B14016.214;43687 B14016.190;32464 B14016.227;43889 B14016.193;35493 B14016.216;44163 B14016.194;40945 B14016.228;44206 B14016.197;41527 B14016.218;44275 B14016.198;40945 B14016.229;44206 B14016.201;41527 B14016.220;44275 B14016.202;44381 B14016.230;44453 B14016.205;44504 B14016.222;44559 B14016.206"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12056 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-237145) 33554432, degreeTerms% "12056 1;12058 -1;22590 -1;23334 -1;28206 -1;31026 -1;28243 -1;31037 -1;35181 -1;37936 -1;30751 -1;31154 -1;37879 -1;38032 -1;37887 -1;38040 -1;43664 -1;43687 -1;38369 -1;43937 -1;40928 -1;44196 -1;40945 -1;44206 -1;41527 -1;44275 -1;44299 -1;44324 -1;44375 -1;44447 -1;44381 -1;44453 -1;44504 -1;44559 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12058 B14016.231;22590 B14016.232;23334 B14016.179;28206 B14016.209;31026 B14016.180;28243 B14016.224;31037 B14016.181;35181 B14016.210;37936 B14016.182;30751 B14016.233;31154 B14016.187;37879 B14016.213;38032 B14016.188;37887 B14016.226;38040 B14016.189;43664 B14016.214;43687 B14016.190;38369 B14016.234;43937 B14016.195;40928 B14016.217;44196 B14016.196;40945 B14016.228;44206 B14016.197;41527 B14016.218;44275 B14016.198;44299 B14016.235;44324 B14016.203;44375 B14016.221;44447 B14016.204;44381 B14016.230;44453 B14016.205;44504 B14016.222;44559 B14016.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14144
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14160

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12056 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-237145) 33554432, degreeTerms% "12056 1;12058 -1;22590 -1;23334 -1;28206 -1;31026 -1;28243 -1;31037 -1;35181 -1;37936 -1;30751 -1;31154 -1;37879 -1;38032 -1;37887 -1;38040 -1;43664 -1;43687 -1;38369 -1;43937 -1;40928 -1;44196 -1;40945 -1;44206 -1;41527 -1;44275 -1;44299 -1;44324 -1;44375 -1;44447 -1;44381 -1;44453 -1;44504 -1;44559 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12058 B14016.231;22590 B14016.232;23334 B14016.179;28206 B14016.209;31026 B14016.180;28243 B14016.224;31037 B14016.181;35181 B14016.210;37936 B14016.182;30751 B14016.233;31154 B14016.187;37879 B14016.213;38032 B14016.188;37887 B14016.226;38040 B14016.189;43664 B14016.214;43687 B14016.190;38369 B14016.234;43937 B14016.195;40928 B14016.217;44196 B14016.196;40945 B14016.228;44206 B14016.197;41527 B14016.218;44275 B14016.198;44299 B14016.235;44324 B14016.203;44375 B14016.221;44447 B14016.204;44381 B14016.230;44453 B14016.205;44504 B14016.222;44559 B14016.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12056 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1692017) 67108864, degreeTerms% "12056 1;12057 -1;30889 -1;43762 -1;32443 -1;43881 -1;32464 -1;43889 -1;35493 -1;44163 -1;38369 -2;43937 -2;40928 -2;44196 -2;40945 -2;44206 -2;41527 -2;44275 -2;44299 -1;44324 -1;44375 -1;44447 -1;44381 -1;44453 -1;44504 -1;44559 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12057 B14016.174;30889 B14016.236;43762 B14016.191;32443 B14016.215;43881 B14016.192;32464 B14016.227;43889 B14016.193;35493 B14016.216;44163 B14016.194;38369 B14016.234;43937 B14016.195;40928 B14016.217;44196 B14016.196;40945 B14016.228;44206 B14016.197;41527 B14016.218;44275 B14016.198;38369 B14016.237;43937 B14016.199;40928 B14016.219;44196 B14016.200;40945 B14016.229;44206 B14016.201;41527 B14016.220;44275 B14016.202;44299 B14016.235;44324 B14016.203;44375 B14016.221;44447 B14016.204;44381 B14016.230;44453 B14016.205;44504 B14016.222;44559 B14016.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12062 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (118183) 16777216, degreeTerms% "12062 1;12066 -1;21579 -1;23304 -2;30955 -1;23346 -2;31050 -4;37945 -2;31165 -1;38043 -2;43688 -1;43749 -1;43890 -2;44164 -1;43941 -2;44208 -4;44276 -2;44328 -1;44454 -2;44560 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12066 B14016.174;21579 B14016.175;23304 B14016.176;23304 B14016.177;30955 B14016.178;23346 B14016.179;31050 B14016.180;31050 B14016.181;37945 B14016.182;23346 B14016.183;31050 B14016.184;31050 B14016.185;37945 B14016.186;31165 B14016.187;38043 B14016.188;38043 B14016.189;43688 B14016.190;43749 B14016.191;43890 B14016.192;43890 B14016.193;44164 B14016.194;43941 B14016.195;44208 B14016.196;44208 B14016.197;44276 B14016.198;43941 B14016.199;44208 B14016.200;44208 B14016.201;44276 B14016.202;44328 B14016.203;44454 B14016.204;44454 B14016.205;44560 B14016.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12062 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (370931) 67108864, degreeTerms% "12062 1;12065 -1;22021 -1;23304 -1;25359 -1;30955 -1;28253 -2;31050 -2;35193 -2;37945 -2;37890 -1;38043 -1;43665 -1;43688 -1;32450 -1;43890 -1;35494 -1;44164 -1;40952 -2;44208 -2;41545 -2;44276 -2;44382 -1;44454 -1;44505 -1;44560 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12065 B14016.242;22021 B14016.207;23304 B14016.176;25359 B14016.208;30955 B14016.178;28253 B14016.209;31050 B14016.180;35193 B14016.210;37945 B14016.182;28253 B14016.211;31050 B14016.184;35193 B14016.212;37945 B14016.186;37890 B14016.213;38043 B14016.188;43665 B14016.214;43688 B14016.190;32450 B14016.215;43890 B14016.192;35494 B14016.216;44164 B14016.194;40952 B14016.217;44208 B14016.196;41545 B14016.218;44276 B14016.198;40952 B14016.219;44208 B14016.200;41545 B14016.220;44276 B14016.202;44382 B14016.221;44454 B14016.204;44505 B14016.222;44560 B14016.206"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (370931) 67108864, degreeTerms% "12062 1;12065 -1;22021 -1;23304 -1;25359 -1;30955 -1;28253 -2;31050 -2;35193 -2;37945 -2;37890 -1;38043 -1;43665 -1;43688 -1;32450 -1;43890 -1;35494 -1;44164 -1;40952 -2;44208 -2;41545 -2;44276 -2;44382 -1;44454 -1;44505 -1;44560 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12062 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-471461) 67108864, degreeTerms% "12062 1;12064 -1;22605 -1;23346 -1;28253 -2;31050 -2;35193 -1;37945 -1;30756 -1;31165 -1;37890 -2;38043 -2;43665 -1;43688 -1;38377 -1;43941 -1;40952 -2;44208 -2;41545 -1;44276 -1;44303 -1;44328 -1;44382 -2;44454 -2;44505 -1;44560 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12064 B14016.231;22605 B14016.232;23346 B14016.179;28253 B14016.209;31050 B14016.180;28253 B14016.224;31050 B14016.181;35193 B14016.210;37945 B14016.182;30756 B14016.233;31165 B14016.187;37890 B14016.213;38043 B14016.188;37890 B14016.226;38043 B14016.189;43665 B14016.214;43688 B14016.190;38377 B14016.234;43941 B14016.195;40952 B14016.217;44208 B14016.196;40952 B14016.243;44208 B14016.197;41545 B14016.218;44276 B14016.198;44303 B14016.235;44328 B14016.203;44382 B14016.221;44454 B14016.204;44382 B14016.230;44454 B14016.205;44505 B14016.222;44560 B14016.206"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-471461) 67108864, degreeTerms% "12062 1;12064 -1;22605 -1;23346 -1;28253 -2;31050 -2;35193 -1;37945 -1;30756 -1;31165 -1;37890 -2;38043 -2;43665 -1;43688 -1;38377 -1;43941 -1;40952 -2;44208 -2;41545 -1;44276 -1;44303 -1;44328 -1;44382 -2;44454 -2;44505 -1;44560 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12062 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1605867) 67108864, degreeTerms% "12062 1;12063 -1;30865 -1;43749 -1;32450 -2;43890 -2;35494 -1;44164 -1;38377 -2;43941 -2;40952 -4;44208 -4;41545 -2;44276 -2;44303 -1;44328 -1;44382 -2;44454 -2;44505 -1;44560 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12063 B14016.174;30865 B14016.236;43749 B14016.191;32450 B14016.215;43890 B14016.192;32450 B14016.227;43890 B14016.193;35494 B14016.216;44164 B14016.194;38377 B14016.234;43941 B14016.195;40952 B14016.217;44208 B14016.196;40952 B14016.243;44208 B14016.197;41545 B14016.218;44276 B14016.198;38377 B14016.237;43941 B14016.199;40952 B14016.219;44208 B14016.200;40952 B14016.244;44208 B14016.201;41545 B14016.220;44276 B14016.202;44303 B14016.235;44328 B14016.203;44382 B14016.221;44454 B14016.204;44382 B14016.230;44454 B14016.205;44505 B14016.222;44560 B14016.206"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12067 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-511985) 67108864, degreeTerms% "12067 1;12071 -1;21581 -1;23305 -2;30956 -1;23350 -2;31052 -4;37946 -2;31169 -1;38045 -2;43689 -1;43753 -1;43893 -2;44166 -1;43946 -2;44211 -4;44277 -2;44332 -1;44455 -2;44561 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12071 B14016.174;21581 B14016.175;23305 B14016.176;23305 B14016.177;30956 B14016.178;23350 B14016.179;31052 B14016.180;31052 B14016.181;37946 B14016.182;23350 B14016.183;31052 B14016.184;31052 B14016.185;37946 B14016.186;31169 B14016.187;38045 B14016.188;38045 B14016.189;43689 B14016.190;43753 B14016.191;43893 B14016.192;43893 B14016.193;44166 B14016.194;43946 B14016.195;44211 B14016.196;44211 B14016.197;44277 B14016.198;43946 B14016.199;44211 B14016.200;44211 B14016.201;44277 B14016.202;44332 B14016.203;44455 B14016.204;44455 B14016.205;44561 B14016.206"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12067 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-192683) 33554432, degreeTerms% "12067 1;12070 -1;22001 -1;23305 -1;25337 -1;30956 -1;28218 -2;31052 -2;35168 -2;37946 -2;37892 -1;38045 -1;43666 -1;43689 -1;32422 -1;43893 -1;35477 -1;44166 -1;40922 -2;44211 -2;41499 -2;44277 -2;44383 -1;44455 -1;44506 -1;44561 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12070 B14016.242;22001 B14016.207;23305 B14016.176;25337 B14016.208;30956 B14016.178;28218 B14016.209;31052 B14016.180;35168 B14016.210;37946 B14016.182;28218 B14016.211;31052 B14016.184;35168 B14016.212;37946 B14016.186;37892 B14016.213;38045 B14016.188;43666 B14016.214;43689 B14016.190;32422 B14016.215;43893 B14016.192;35477 B14016.216;44166 B14016.194;40922 B14016.249;44211 B14016.196;41499 B14016.218;44277 B14016.198;40922 B14016.250;44211 B14016.200;41499 B14016.220;44277 B14016.202;44383 B14016.221;44455 B14016.204;44506 B14016.222;44561 B14016.206"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-192683) 33554432, degreeTerms% "12067 1;12070 -1;22001 -1;23305 -1;25337 -1;30956 -1;28218 -2;31052 -2;35168 -2;37946 -2;37892 -1;38045 -1;43666 -1;43689 -1;32422 -1;43893 -1;35477 -1;44166 -1;40922 -2;44211 -2;41499 -2;44277 -2;44383 -1;44455 -1;44506 -1;44561 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12067 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-228637) 33554432, degreeTerms% "12067 1;12069 -1;22606 -1;23350 -1;28218 -2;31052 -2;35168 -1;37946 -1;30760 -1;31169 -1;37892 -2;38045 -2;43666 -1;43689 -1;38379 -1;43946 -1;40922 -2;44211 -2;41499 -1;44277 -1;44307 -1;44332 -1;44383 -2;44455 -2;44506 -1;44561 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12069 B14016.231;22606 B14016.232;23350 B14016.179;28218 B14016.209;31052 B14016.180;28218 B14016.224;31052 B14016.181;35168 B14016.210;37946 B14016.182;30760 B14016.233;31169 B14016.187;37892 B14016.213;38045 B14016.188;37892 B14016.226;38045 B14016.189;43666 B14016.214;43689 B14016.190;38379 B14016.234;43946 B14016.195;40922 B14016.249;44211 B14016.196;40922 B14016.228;44211 B14016.197;41499 B14016.218;44277 B14016.198;44307 B14016.235;44332 B14016.203;44383 B14016.221;44455 B14016.204;44383 B14016.230;44455 B14016.205;44506 B14016.222;44561 B14016.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-228637) 33554432, degreeTerms% "12067 1;12069 -1;22606 -1;23350 -1;28218 -2;31052 -2;35168 -1;37946 -1;30760 -1;31169 -1;37892 -2;38045 -2;43666 -1;43689 -1;38379 -1;43946 -1;40922 -2;44211 -2;41499 -1;44277 -1;44307 -1;44332 -1;44383 -2;44455 -2;44506 -1;44561 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12067 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-76209) 16777216, degreeTerms% "12067 1;12068 -1;30867 -1;43753 -1;32422 -2;43893 -2;35477 -1;44166 -1;38379 -2;43946 -2;40922 -4;44211 -4;41499 -2;44277 -2;44307 -1;44332 -1;44383 -2;44455 -2;44506 -1;44561 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12068 B14016.174;30867 B14016.236;43753 B14016.191;32422 B14016.215;43893 B14016.192;32422 B14016.227;43893 B14016.193;35477 B14016.216;44166 B14016.194;38379 B14016.234;43946 B14016.195;40922 B14016.249;44211 B14016.196;40922 B14016.228;44211 B14016.197;41499 B14016.218;44277 B14016.198;38379 B14016.237;43946 B14016.199;40922 B14016.250;44211 B14016.200;40922 B14016.229;44211 B14016.201;41499 B14016.220;44277 B14016.202;44307 B14016.235;44332 B14016.203;44383 B14016.221;44455 B14016.204;44383 B14016.230;44455 B14016.205;44506 B14016.222;44561 B14016.206"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12072 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-334625) 33554432, degreeTerms% "12072 1;12078 -1;21582 -1;23306 -1;23308 -1;30957 -1;23347 -1;31051 -1;31055 -1;37947 -1;23351 -1;31053 -1;31058 -1;37949 -1;31167 -1;38044 -1;38047 -1;43690 -1;43754 -1;43894 -1;43895 -1;44167 -1;43944 -1;44210 -1;44213 -1;44278 -1;43947 -1;44212 -1;44215 -1;44279 -1;44331 -1;44456 -1;44457 -1;44562 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12078 B14016.174;21582 B14016.175;23306 B14016.176;23308 B14016.177;30957 B14016.178;23347 B14016.179;31051 B14016.180;31055 B14016.181;37947 B14016.182;23351 B14016.183;31053 B14016.184;31058 B14016.185;37949 B14016.186;31167 B14016.187;38044 B14016.188;38047 B14016.189;43690 B14016.190;43754 B14016.191;43894 B14016.192;43895 B14016.193;44167 B14016.194;43944 B14016.195;44210 B14016.196;44213 B14016.197;44278 B14016.198;43947 B14016.199;44212 B14016.200;44215 B14016.201;44279 B14016.202;44331 B14016.203;44456 B14016.204;44457 B14016.205;44562 B14016.206"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12072 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-448087) 16777216, degreeTerms% "12072 1;12077 -1;22008 -1;23306 -1;25353 -1;30957 -1;28199 -1;31051 -1;35176 -1;37947 -1;28226 -1;31053 -1;35189 -1;37949 -1;37891 -1;38044 -1;43667 -1;43690 -1;32431 -1;43894 -1;35485 -1;44167 -1;40921 -1;44210 -1;41511 -1;44278 -1;40937 -1;44212 -1;41535 -1;44279 -1;44384 -1;44456 -1;44507 -1;44562 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12077 B14016.174;22008 B14016.207;23306 B14016.176;25353 B14016.208;30957 B14016.178;28199 B14016.209;31051 B14016.180;35176 B14016.210;37947 B14016.182;28226 B14016.211;31053 B14016.184;35189 B14016.212;37949 B14016.186;37891 B14016.213;38044 B14016.188;43667 B14016.214;43690 B14016.190;32431 B14016.215;43894 B14016.192;35485 B14016.216;44167 B14016.194;40921 B14016.217;44210 B14016.196;41511 B14016.218;44278 B14016.198;40937 B14016.219;44212 B14016.200;41535 B14016.220;44279 B14016.202;44384 B14016.221;44456 B14016.204;44507 B14016.222;44562 B14016.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14160
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14176

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12072 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-401631) 33554432, degreeTerms% "12072 1;12076 -1;22022 -1;23308 -1;25353 -1;30957 -1;28239 -1;31055 -1;35176 -1;37947 -1;28254 -1;31058 -1;35189 -1;37949 -1;37895 -1;38047 -1;43667 -1;43690 -1;32452 -1;43895 -1;35485 -1;44167 -1;40941 -1;44213 -1;41511 -1;44278 -1;40951 -1;44215 -1;41535 -1;44279 -1;44385 -1;44457 -1;44507 -1;44562 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12076 B14016.174;22022 B14016.223;23308 B14016.177;25353 B14016.208;30957 B14016.178;28239 B14016.224;31055 B14016.181;35176 B14016.210;37947 B14016.182;28254 B14016.225;31058 B14016.185;35189 B14016.212;37949 B14016.186;37895 B14016.226;38047 B14016.189;43667 B14016.214;43690 B14016.190;32452 B14016.227;43895 B14016.193;35485 B14016.216;44167 B14016.194;40941 B14016.243;44213 B14016.197;41511 B14016.218;44278 B14016.198;40951 B14016.229;44215 B14016.201;41535 B14016.220;44279 B14016.202;44385 B14016.230;44457 B14016.205;44507 B14016.222;44562 B14016.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12072 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-678969) 67108864, degreeTerms% "12072 1;12075 -1;22584 -1;23347 -1;28199 -1;31051 -1;28239 -1;31055 -1;35176 -1;37947 -1;30758 -1;31167 -1;37891 -1;38044 -1;37895 -1;38047 -1;43667 -1;43690 -1;38357 -1;43944 -1;40921 -1;44210 -1;40941 -1;44213 -1;41511 -1;44278 -1;44306 -1;44331 -1;44384 -1;44456 -1;44385 -1;44457 -1;44507 -1;44562 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12075 B14016.174;22584 B14016.232;23347 B14016.179;28199 B14016.209;31051 B14016.180;28239 B14016.224;31055 B14016.181;35176 B14016.210;37947 B14016.182;30758 B14016.233;31167 B14016.187;37891 B14016.213;38044 B14016.188;37895 B14016.226;38047 B14016.189;43667 B14016.214;43690 B14016.190;38357 B14016.234;43944 B14016.195;40921 B14016.217;44210 B14016.196;40941 B14016.243;44213 B14016.197;41511 B14016.218;44278 B14016.198;44306 B14016.235;44331 B14016.203;44384 B14016.221;44456 B14016.204;44385 B14016.230;44457 B14016.205;44507 B14016.222;44562 B14016.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12072 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3316177) 67108864, degreeTerms% "12072 1;12074 -1;22607 -1;23351 -1;28226 -1;31053 -1;28254 -1;31058 -1;35189 -1;37949 -1;30758 -1;31167 -1;37891 -1;38044 -1;37895 -1;38047 -1;43667 -1;43690 -1;38381 -1;43947 -1;40937 -1;44212 -1;40951 -1;44215 -1;41535 -1;44279 -1;44306 -1;44331 -1;44384 -1;44456 -1;44385 -1;44457 -1;44507 -1;44562 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12074 B14016.174;22607 B14016.254;23351 B14016.183;28226 B14016.211;31053 B14016.184;28254 B14016.225;31058 B14016.185;35189 B14016.212;37949 B14016.186;30758 B14016.233;31167 B14016.187;37891 B14016.213;38044 B14016.188;37895 B14016.226;38047 B14016.189;43667 B14016.214;43690 B14016.190;38381 B14016.237;43947 B14016.199;40937 B14016.219;44212 B14016.200;40951 B14016.229;44215 B14016.201;41535 B14016.220;44279 B14016.202;44306 B14016.235;44331 B14016.203;44384 B14016.221;44456 B14016.204;44385 B14016.230;44457 B14016.205;44507 B14016.222;44562 B14016.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12072 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4617011) 33554432, degreeTerms% "12072 1;12073 -1;30868 -1;43754 -1;32431 -1;43894 -1;32452 -1;43895 -1;35485 -1;44167 -1;38357 -1;43944 -1;40921 -1;44210 -1;40941 -1;44213 -1;41511 -1;44278 -1;38381 -1;43947 -1;40937 -1;44212 -1;40951 -1;44215 -1;41535 -1;44279 -1;44306 -1;44331 -1;44384 -1;44456 -1;44385 -1;44457 -1;44507 -1;44562 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12073 B14016.174;30868 B14016.236;43754 B14016.191;32431 B14016.215;43894 B14016.192;32452 B14016.227;43895 B14016.193;35485 B14016.216;44167 B14016.194;38357 B14016.234;43944 B14016.195;40921 B14016.217;44210 B14016.196;40941 B14016.243;44213 B14016.197;41511 B14016.218;44278 B14016.198;38381 B14016.237;43947 B14016.199;40937 B14016.219;44212 B14016.200;40951 B14016.229;44215 B14016.201;41535 B14016.220;44279 B14016.202;44306 B14016.235;44331 B14016.203;44384 B14016.221;44456 B14016.204;44385 B14016.230;44457 B14016.205;44507 B14016.222;44562 B14016.206"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12079 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-738303) 67108864, degreeTerms% "12079 1;12083 -1;21583 -1;23309 -2;30959 -1;23348 -2;31056 -4;37951 -2;31166 -1;38046 -2;43691 -1;43755 -1;43896 -2;44168 -1;43945 -2;44214 -4;44280 -2;44330 -1;44458 -2;44563 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12083 B14016.174;21583 B14016.175;23309 B14016.176;23309 B14016.177;30959 B14016.178;23348 B14016.179;31056 B14016.180;31056 B14016.181;37951 B14016.182;23348 B14016.183;31056 B14016.184;31056 B14016.185;37951 B14016.186;31166 B14016.187;38046 B14016.188;38046 B14016.189;43691 B14016.190;43755 B14016.191;43896 B14016.192;43896 B14016.193;44168 B14016.194;43945 B14016.195;44214 B14016.196;44214 B14016.197;44280 B14016.198;43945 B14016.199;44214 B14016.200;44214 B14016.201;44280 B14016.202;44330 B14016.203;44458 B14016.204;44458 B14016.205;44563 B14016.206"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12079 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-130603) 16777216, degreeTerms% "12079 1;12082 -1;22023 -1;23309 -1;25360 -1;30959 -1;28244 -2;31056 -2;35192 -2;37951 -2;37894 -1;38046 -1;43668 -1;43691 -1;32454 -1;43896 -1;35496 -1;44168 -1;40950 -2;44214 -2;41542 -2;44280 -2;44386 -1;44458 -1;44508 -1;44563 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12082 B14016.242;22023 B14016.207;23309 B14016.176;25360 B14016.208;30959 B14016.178;28244 B14016.209;31056 B14016.180;35192 B14016.210;37951 B14016.182;28244 B14016.211;31056 B14016.184;35192 B14016.212;37951 B14016.186;37894 B14016.213;38046 B14016.188;43668 B14016.214;43691 B14016.190;32454 B14016.215;43896 B14016.192;35496 B14016.216;44168 B14016.194;40950 B14016.217;44214 B14016.196;41542 B14016.218;44280 B14016.198;40950 B14016.219;44214 B14016.200;41542 B14016.220;44280 B14016.202;44386 B14016.221;44458 B14016.204;44508 B14016.222;44563 B14016.206"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-130603) 16777216, degreeTerms% "12079 1;12082 -1;22023 -1;23309 -1;25360 -1;30959 -1;28244 -2;31056 -2;35192 -2;37951 -2;37894 -1;38046 -1;43668 -1;43691 -1;32454 -1;43896 -1;35496 -1;44168 -1;40950 -2;44214 -2;41542 -2;44280 -2;44386 -1;44458 -1;44508 -1;44563 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12079 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-480443) 67108864, degreeTerms% "12079 1;12081 -1;22591 -1;23348 -1;28244 -2;31056 -2;35192 -1;37951 -1;30757 -1;31166 -1;37894 -2;38046 -2;43668 -1;43691 -1;38366 -1;43945 -1;40950 -2;44214 -2;41542 -1;44280 -1;44305 -1;44330 -1;44386 -2;44458 -2;44508 -1;44563 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12081 B14016.231;22591 B14016.232;23348 B14016.179;28244 B14016.209;31056 B14016.180;28244 B14016.224;31056 B14016.181;35192 B14016.210;37951 B14016.182;30757 B14016.233;31166 B14016.187;37894 B14016.213;38046 B14016.188;37894 B14016.226;38046 B14016.189;43668 B14016.214;43691 B14016.190;38366 B14016.234;43945 B14016.195;40950 B14016.217;44214 B14016.196;40950 B14016.243;44214 B14016.197;41542 B14016.218;44280 B14016.198;44305 B14016.235;44330 B14016.203;44386 B14016.221;44458 B14016.204;44386 B14016.230;44458 B14016.205;44508 B14016.222;44563 B14016.206"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-480443) 67108864, degreeTerms% "12079 1;12081 -1;22591 -1;23348 -1;28244 -2;31056 -2;35192 -1;37951 -1;30757 -1;31166 -1;37894 -2;38046 -2;43668 -1;43691 -1;38366 -1;43945 -1;40950 -2;44214 -2;41542 -1;44280 -1;44305 -1;44330 -1;44386 -2;44458 -2;44508 -1;44563 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12079 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-781871) 67108864, degreeTerms% "12079 1;12080 -1;30870 -1;43755 -1;32454 -2;43896 -2;35496 -1;44168 -1;38366 -2;43945 -2;40950 -4;44214 -4;41542 -2;44280 -2;44305 -1;44330 -1;44386 -2;44458 -2;44508 -1;44563 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12080 B14016.174;30870 B14016.236;43755 B14016.191;32454 B14016.215;43896 B14016.192;32454 B14016.227;43896 B14016.193;35496 B14016.216;44168 B14016.194;38366 B14016.234;43945 B14016.195;40950 B14016.217;44214 B14016.196;40950 B14016.243;44214 B14016.197;41542 B14016.218;44280 B14016.198;38366 B14016.237;43945 B14016.199;40950 B14016.219;44214 B14016.200;40950 B14016.244;44214 B14016.201;41542 B14016.220;44280 B14016.202;44305 B14016.235;44330 B14016.203;44386 B14016.221;44458 B14016.204;44386 B14016.230;44458 B14016.205;44508 B14016.222;44563 B14016.206"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03275 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-582229) 67108864, degreeTerms% "03275 1;03276 -1;12088 -1;13193 -2;14540 -1;14029 -2;14882 -4;15261 -2;15423 -1;15510 -2;15700 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03276 B14016.2;12088 B14016.143;13193 B14016.144;13193 B14016.145;14540 B14016.266;14029 B14016.147;14882 B14016.245;14882 B14016.149;15261 B14016.267;14029 B14016.151;14882 B14016.246;14882 B14016.153;15261 B14016.252;15423 B14016.155;15510 B14016.156;15510 B14016.157;15700 B14016.158"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03275 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-212501) 33554432, degreeTerms% "03275 1;03282 -1;06813 -1;13193 -1;08138 -1;14540 -1;10727 -2;14882 -2;11607 -2;15261 -2;14052 -1;15510 -1;14400 -1;15700 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03282 B14016.240;06813 B14016.159;08138 B14016.268;10727 B14016.247;11607 B14016.162;10727 B14016.248;11607 B14016.164;14052 B14016.165;14400 B14016.166;13193 B14016.144;14540 B14016.266;14882 B14016.245;15261 B14016.267;14882 B14016.246;15261 B14016.252;15510 B14016.156;15700 B14016.158"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-212501) 33554432, degreeTerms% "03275 1;03282 -1;06813 -1;13193 -1;08138 -1;14540 -1;10727 -2;14882 -2;11607 -2;15261 -2;14052 -1;15510 -1;14400 -1;15700 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03275 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-39737) 8388608, degreeTerms% "03275 1;03278 -1;09030 -1;14029 -1;10727 -2;14882 -2;11607 -1;15261 -1;13390 -1;15423 -1;14052 -2;15510 -2;14400 -1;15700 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03278 B14016.171;09030 B14016.172;10727 B14016.247;10727 B14016.168;11607 B14016.162;13390 B14016.173;14052 B14016.165;14052 B14016.170;14400 B14016.166;14029 B14016.147;14882 B14016.245;14882 B14016.149;15261 B14016.267;15423 B14016.155;15510 B14016.156;15510 B14016.157;15700 B14016.158"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-39737) 8388608, degreeTerms% "03275 1;03278 -1;09030 -1;14029 -1;10727 -2;14882 -2;11607 -1;15261 -1;13390 -1;15423 -1;14052 -2;15510 -2;14400 -1;15700 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12084 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1512405) 67108864, degreeTerms% "12084 1;12088 -1;21584 -1;23310 -2;30960 -1;23366 -2;31067 -4;37952 -2;31184 -1;38054 -2;43692 -1;43767 -1;43908 -2;44169 -1;43968 -2;44216 -4;44281 -2;44333 -1;44459 -2;44564 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12088 B14016.174;21584 B14016.175;23310 B14016.176;23310 B14016.177;30960 B14016.178;23366 B14016.179;31067 B14016.180;31067 B14016.181;37952 B14016.182;23366 B14016.183;31067 B14016.184;31067 B14016.185;37952 B14016.186;31184 B14016.187;38054 B14016.188;38054 B14016.189;43692 B14016.190;43767 B14016.191;43908 B14016.192;43908 B14016.193;44169 B14016.194;43968 B14016.195;44216 B14016.269;44216 B14016.270;44281 B14016.198;43968 B14016.199;44216 B14016.271;44216 B14016.272;44281 B14016.202;44333 B14016.273;44459 B14016.204;44459 B14016.205;44564 B14016.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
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

end EN.Certificate.ReplayDegreeRows.Rows14176
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14192

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12084 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-16089) 33554432, degreeTerms% "12084 1;12087 -1;21997 -1;23310 -1;25333 -1;30960 -1;28211 -2;31067 -2;35163 -2;37952 -2;37906 -1;38054 -1;43669 -1;43692 -1;32418 -1;43908 -1;35474 -1;44169 -1;40911 -2;44216 -2;41491 -2;44281 -2;44387 -1;44459 -1;44509 -1;44564 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12087 B14016.242;21997 B14016.207;23310 B14016.176;25333 B14016.208;30960 B14016.178;28211 B14016.209;31067 B14016.180;35163 B14016.210;37952 B14016.182;28211 B14016.211;31067 B14016.184;35163 B14016.212;37952 B14016.186;37906 B14016.213;38054 B14016.188;43669 B14016.214;43692 B14016.190;32418 B14016.215;43908 B14016.192;35474 B14016.216;44169 B14016.194;40911 B14016.249;44216 B14016.269;41491 B14016.218;44281 B14016.198;40911 B14016.250;44216 B14016.271;41491 B14016.220;44281 B14016.202;44387 B14016.221;44459 B14016.204;44509 B14016.222;44564 B14016.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-16089) 33554432, degreeTerms% "12084 1;12087 -1;21997 -1;23310 -1;25333 -1;30960 -1;28211 -2;31067 -2;35163 -2;37952 -2;37906 -1;38054 -1;43669 -1;43692 -1;32418 -1;43908 -1;35474 -1;44169 -1;40911 -2;44216 -2;41491 -2;44281 -2;44387 -1;44459 -1;44509 -1;44564 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12084 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-30295) 33554432, degreeTerms% "12084 1;12086 -1;22608 -1;23366 -1;28211 -2;31067 -2;35163 -1;37952 -1;30775 -1;31184 -1;37906 -2;38054 -2;43669 -1;43692 -1;38386 -1;43968 -1;40911 -2;44216 -2;41491 -1;44281 -1;44308 -1;44333 -1;44387 -2;44459 -2;44509 -1;44564 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12086 B14016.231;22608 B14016.232;23366 B14016.179;28211 B14016.209;31067 B14016.180;28211 B14016.224;31067 B14016.181;35163 B14016.210;37952 B14016.182;30775 B14016.233;31184 B14016.187;37906 B14016.213;38054 B14016.188;37906 B14016.226;38054 B14016.189;43669 B14016.214;43692 B14016.190;38386 B14016.234;43968 B14016.195;40911 B14016.249;44216 B14016.269;40911 B14016.228;44216 B14016.270;41491 B14016.218;44281 B14016.198;44308 B14016.274;44333 B14016.273;44387 B14016.221;44459 B14016.204;44387 B14016.230;44459 B14016.205;44509 B14016.222;44564 B14016.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-30295) 33554432, degreeTerms% "12084 1;12086 -1;22608 -1;23366 -1;28211 -2;31067 -2;35163 -1;37952 -1;30775 -1;31184 -1;37906 -2;38054 -2;43669 -1;43692 -1;38386 -1;43968 -1;40911 -2;44216 -2;41491 -1;44281 -1;44308 -1;44333 -1;44387 -2;44459 -2;44509 -1;44564 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12084 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1563689) 67108864, degreeTerms% "12084 1;12085 -1;30876 -1;43767 -1;32418 -2;43908 -2;35474 -1;44169 -1;38386 -2;43968 -2;40911 -4;44216 -4;41491 -2;44281 -2;44308 -1;44333 -1;44387 -2;44459 -2;44509 -1;44564 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12085 B14016.174;30876 B14016.236;43767 B14016.191;32418 B14016.215;43908 B14016.192;32418 B14016.227;43908 B14016.193;35474 B14016.216;44169 B14016.194;38386 B14016.234;43968 B14016.195;40911 B14016.249;44216 B14016.269;40911 B14016.228;44216 B14016.270;41491 B14016.218;44281 B14016.198;38386 B14016.237;43968 B14016.199;40911 B14016.250;44216 B14016.271;40911 B14016.229;44216 B14016.272;41491 B14016.220;44281 B14016.202;44308 B14016.274;44333 B14016.273;44387 B14016.221;44459 B14016.204;44387 B14016.230;44459 B14016.205;44509 B14016.222;44564 B14016.206"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03287 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-40993) 2097152, degreeTerms% "03287 1;03288 -1;12095 -1;13200 -1;13225 -1;14544 -1;13879 -1;14889 -1;14915 -1;15266 -1;14036 -1;14908 -1;14929 -1;15272 -1;15428 -1;15521 -1;15534 -1;15710 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03288 B14016.2;12095 B14016.143;13200 B14016.144;13225 B14016.145;14544 B14016.275;13879 B14016.147;14889 B14016.245;14915 B14016.149;15266 B14016.150;14036 B14016.151;14908 B14016.246;14929 B14016.153;15272 B14016.252;15428 B14016.155;15521 B14016.156;15534 B14016.157;15710 B14016.158"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03287 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-649507) 67108864, degreeTerms% "03287 1;03302 -1;06819 -1;13200 -1;08142 -1;14544 -1;10734 -1;14889 -1;11612 -1;15266 -1;10739 -1;14908 -1;11618 -1;15272 -1;14058 -1;15521 -1;14404 -1;15710 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03302 B14016.2;06819 B14016.159;08142 B14016.268;10734 B14016.247;11612 B14016.162;10739 B14016.248;11618 B14016.164;14058 B14016.165;14404 B14016.166;13200 B14016.144;14544 B14016.275;14889 B14016.245;15266 B14016.150;14908 B14016.246;15272 B14016.252;15521 B14016.156;15710 B14016.158"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03287 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (117601) 67108864, degreeTerms% "03287 1;03297 -1;06838 -1;13225 -1;08142 -1;14544 -1;10760 -1;14915 -1;11612 -1;15266 -1;10767 -1;14929 -1;11618 -1;15272 -1;14077 -1;15534 -1;14404 -1;15710 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03297 B14016.2;06838 B14016.167;08142 B14016.268;10760 B14016.168;11612 B14016.162;10767 B14016.169;11618 B14016.164;14077 B14016.170;14404 B14016.166;13225 B14016.145;14544 B14016.275;14915 B14016.149;15266 B14016.150;14929 B14016.153;15272 B14016.252;15534 B14016.157;15710 B14016.158"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03287 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-138999) 67108864, degreeTerms% "03287 1;03293 -1;08937 -1;13879 -1;10734 -1;14889 -1;10760 -1;14915 -1;11612 -1;15266 -1;13395 -1;15428 -1;14058 -1;15521 -1;14077 -1;15534 -1;14404 -1;15710 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03293 B14016.2;08937 B14016.172;10734 B14016.247;10760 B14016.168;11612 B14016.162;13395 B14016.173;14058 B14016.165;14077 B14016.170;14404 B14016.166;13879 B14016.147;14889 B14016.245;14915 B14016.149;15266 B14016.150;15428 B14016.155;15521 B14016.156;15534 B14016.157;15710 B14016.158"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03287 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-800273) 67108864, degreeTerms% "03287 1;03290 -1;09036 -1;14036 -1;10739 -1;14908 -1;10767 -1;14929 -1;11618 -1;15272 -1;13395 -1;15428 -1;14058 -1;15521 -1;14077 -1;15534 -1;14404 -1;15710 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03290 B14016.2;09036 B14016.253;10739 B14016.248;10767 B14016.169;11618 B14016.164;13395 B14016.173;14058 B14016.165;14077 B14016.170;14404 B14016.166;14036 B14016.151;14908 B14016.246;14929 B14016.153;15272 B14016.252;15428 B14016.155;15521 B14016.156;15534 B14016.157;15710 B14016.158"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12089 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-137123) 8388608, degreeTerms% "12089 1;12095 -1;21585 -1;23311 -1;23313 -1;30961 -1;23356 -1;31060 -1;31070 -1;37953 -1;23367 -1;31068 -1;31073 -1;37955 -1;31180 -1;38050 -1;38057 -1;43694 -1;43768 -1;43909 -1;43910 -1;44170 -1;43962 -1;44217 -1;44219 -1;44282 -1;43969 -1;44218 -1;44220 -1;44283 -1;44334 -1;44460 -1;44461 -1;44565 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12095 B14016.174;21585 B14016.175;23311 B14016.176;23313 B14016.177;30961 B14016.178;23356 B14016.179;31060 B14016.180;31070 B14016.181;37953 B14016.182;23367 B14016.183;31068 B14016.184;31073 B14016.185;37955 B14016.186;31180 B14016.187;38050 B14016.188;38057 B14016.189;43694 B14016.190;43768 B14016.191;43909 B14016.192;43910 B14016.193;44170 B14016.194;43962 B14016.195;44217 B14016.196;44219 B14016.270;44282 B14016.198;43969 B14016.199;44218 B14016.271;44220 B14016.272;44283 B14016.202;44334 B14016.273;44460 B14016.204;44461 B14016.205;44565 B14016.206"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12089 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (378311) 67108864, degreeTerms% "12089 1;12094 -1;21998 -1;23311 -1;25335 -1;30961 -1;28192 -1;31060 -1;35164 -1;37953 -1;28212 -1;31068 -1;35166 -1;37955 -1;37899 -1;38050 -1;43670 -1;43694 -1;32419 -1;43909 -1;35475 -1;44170 -1;40912 -1;44217 -1;41492 -1;44282 -1;40915 -1;44218 -1;41495 -1;44283 -1;44388 -1;44460 -1;44510 -1;44565 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12094 B14016.174;21998 B14016.207;23311 B14016.176;25335 B14016.208;30961 B14016.178;28192 B14016.209;31060 B14016.180;35164 B14016.210;37953 B14016.182;28212 B14016.211;31068 B14016.184;35166 B14016.212;37955 B14016.186;37899 B14016.213;38050 B14016.188;43670 B14016.214;43694 B14016.190;32419 B14016.215;43909 B14016.192;35475 B14016.216;44170 B14016.194;40912 B14016.249;44217 B14016.196;41492 B14016.218;44282 B14016.198;40915 B14016.250;44218 B14016.271;41495 B14016.220;44283 B14016.202;44388 B14016.221;44460 B14016.204;44510 B14016.222;44565 B14016.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12089 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-6611) 1048576, degreeTerms% "12089 1;12093 -1;22002 -1;23313 -1;25335 -1;30961 -1;28214 -1;31070 -1;35164 -1;37953 -1;28219 -1;31073 -1;35166 -1;37955 -1;37909 -1;38057 -1;43670 -1;43694 -1;32424 -1;43910 -1;35475 -1;44170 -1;40916 -1;44219 -1;41492 -1;44282 -1;40918 -1;44220 -1;41495 -1;44283 -1;44389 -1;44461 -1;44510 -1;44565 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12093 B14016.174;22002 B14016.223;23313 B14016.177;25335 B14016.208;30961 B14016.178;28214 B14016.224;31070 B14016.181;35164 B14016.210;37953 B14016.182;28219 B14016.225;31073 B14016.185;35166 B14016.212;37955 B14016.186;37909 B14016.226;38057 B14016.189;43670 B14016.214;43694 B14016.190;32424 B14016.227;43910 B14016.193;35475 B14016.216;44170 B14016.194;40916 B14016.228;44219 B14016.270;41492 B14016.218;44282 B14016.198;40918 B14016.229;44220 B14016.272;41495 B14016.220;44283 B14016.202;44389 B14016.230;44461 B14016.205;44510 B14016.222;44565 B14016.206"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12089 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4569) 16777216, degreeTerms% "12089 1;12092 -1;22585 -1;23356 -1;28192 -1;31060 -1;28214 -1;31070 -1;35164 -1;37953 -1;30771 -1;31180 -1;37899 -1;38050 -1;37909 -1;38057 -1;43670 -1;43694 -1;38359 -1;43962 -1;40912 -1;44217 -1;40916 -1;44219 -1;41492 -1;44282 -1;44309 -1;44334 -1;44388 -1;44460 -1;44389 -1;44461 -1;44510 -1;44565 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12092 B14016.174;22585 B14016.232;23356 B14016.179;28192 B14016.209;31060 B14016.180;28214 B14016.224;31070 B14016.181;35164 B14016.210;37953 B14016.182;30771 B14016.233;31180 B14016.187;37899 B14016.213;38050 B14016.188;37909 B14016.226;38057 B14016.189;43670 B14016.214;43694 B14016.190;38359 B14016.234;43962 B14016.195;40912 B14016.249;44217 B14016.196;40916 B14016.228;44219 B14016.270;41492 B14016.218;44282 B14016.198;44309 B14016.274;44334 B14016.273;44388 B14016.221;44460 B14016.204;44389 B14016.230;44461 B14016.205;44510 B14016.222;44565 B14016.206"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12089 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-567031) 67108864, degreeTerms% "12089 1;12091 -1;22609 -1;23367 -1;28212 -1;31068 -1;28219 -1;31073 -1;35166 -1;37955 -1;30771 -1;31180 -1;37899 -1;38050 -1;37909 -1;38057 -1;43670 -1;43694 -1;38388 -1;43969 -1;40915 -1;44218 -1;40918 -1;44220 -1;41495 -1;44283 -1;44309 -1;44334 -1;44388 -1;44460 -1;44389 -1;44461 -1;44510 -1;44565 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12091 B14016.174;22609 B14016.254;23367 B14016.183;28212 B14016.211;31068 B14016.184;28219 B14016.225;31073 B14016.185;35166 B14016.212;37955 B14016.186;30771 B14016.233;31180 B14016.187;37899 B14016.213;38050 B14016.188;37909 B14016.226;38057 B14016.189;43670 B14016.214;43694 B14016.190;38388 B14016.237;43969 B14016.199;40915 B14016.250;44218 B14016.271;40918 B14016.229;44220 B14016.272;41495 B14016.220;44283 B14016.202;44309 B14016.274;44334 B14016.273;44388 B14016.221;44460 B14016.204;44389 B14016.230;44461 B14016.205;44510 B14016.222;44565 B14016.206"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12089 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-9105) 262144, degreeTerms% "12089 1;12090 -1;30877 -1;43768 -1;32419 -1;43909 -1;32424 -1;43910 -1;35475 -1;44170 -1;38359 -1;43962 -1;40912 -1;44217 -1;40916 -1;44219 -1;41492 -1;44282 -1;38388 -1;43969 -1;40915 -1;44218 -1;40918 -1;44220 -1;41495 -1;44283 -1;44309 -1;44334 -1;44388 -1;44460 -1;44389 -1;44461 -1;44510 -1;44565 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12090 B14016.174;30877 B14016.236;43768 B14016.191;32419 B14016.215;43909 B14016.192;32424 B14016.227;43910 B14016.193;35475 B14016.216;44170 B14016.194;38359 B14016.234;43962 B14016.195;40912 B14016.249;44217 B14016.196;40916 B14016.228;44219 B14016.270;41492 B14016.218;44282 B14016.198;38388 B14016.237;43969 B14016.199;40915 B14016.250;44218 B14016.271;40918 B14016.229;44220 B14016.272;41495 B14016.220;44283 B14016.202;44309 B14016.274;44334 B14016.273;44388 B14016.221;44460 B14016.204;44389 B14016.230;44461 B14016.205;44510 B14016.222;44565 B14016.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14192
end
