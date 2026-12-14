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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11520
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881
public import ENReplay.Keys.P018
public import ENReplay.Keys.P032
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P038
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P052
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows11648

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09501 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1413977) 33554432, degreeTerms% "09501 1;09503 -1;18203 -1;24859 -1;27401 -1;28444 -3;27409 -1;28454 -2;31294 -2;31385 -3;20105 -1;37040 -1;31307 -1;38268 -3;38809 -2;20113 -1;28470 -1;37053 -1;38282 -1;38821 -3;21097 -1;31404 -1;40909 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09503 B11520.143;18203 B11520.144;20105 B11520.145;20113 B11520.146;21097 B11520.147;24859 B11520.148;28444 B11520.149;28454 B11520.150;31385 B11520.151;27401 B11520.152;28444 B11520.153;31294 B11520.154;31385 B11520.155;28444 B11520.156;37040 B11520.157;38268 B11520.158;38809 B11520.159;27409 B11520.160;31307 B11520.161;28470 B11520.162;31404 B11520.163;28454 B11520.164;38268 B11520.213;37053 B11520.166;38821 B11520.167;31294 B11520.168;38268 B11520.169;38282 B11520.170;38821 B11520.171;31385 B11520.172;38809 B11520.214;38821 B11520.174;40909 B11520.175"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09501 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1413977) 33554432, degreeTerms% "09501 1;09503 -1;18203 -1;27401 -1;24859 -1;28444 -3;27409 -1;31294 -2;28454 -2;31385 -3;20105 -1;37040 -1;31307 -1;38268 -3;38809 -2;20113 -1;28470 -1;38282 -1;37053 -1;38821 -3;21097 -1;31404 -1;40909 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09503 B11520.143;18203 B11520.144;20105 B11520.145;20113 B11520.146;21097 B11520.147;24859 B11520.148;28444 B11520.149;28454 B11520.150;31385 B11520.151;27401 B11520.152;28444 B11520.153;31294 B11520.154;31385 B11520.155;28444 B11520.156;37040 B11520.157;38268 B11520.158;38809 B11520.159;27409 B11520.160;31307 B11520.161;28470 B11520.162;31404 B11520.163;28454 B11520.164;38268 B11520.213;37053 B11520.166;38821 B11520.167;31294 B11520.168;38268 B11520.169;38282 B11520.170;38821 B11520.171;31385 B11520.172;38809 B11520.214;38821 B11520.174;40909 B11520.175"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09501 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-7068881) 33554432, degreeTerms% "09501 1;09502 -1;18215 -1;27409 -2;31307 -1;24868 -1;28470 -4;31404 -2;20113 -2;28454 -2;31294 -2;38268 -2;37053 -2;38282 -2;38821 -4;21097 -1;31385 -2;38809 -1;40909 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09502 B11520.215;18215 B11520.192;20113 B11520.146;20113 B11520.177;21097 B11520.147;27409 B11520.216;28454 B11520.150;31294 B11520.179;31385 B11520.151;27409 B11520.194;31294 B11520.154;28454 B11520.181;31385 B11520.155;31307 B11520.207;38268 B11520.158;38268 B11520.217;38809 B11520.159;24868 B11520.196;28470 B11520.162;28470 B11520.185;31404 B11520.163;28470 B11520.197;37053 B11520.166;38282 B11520.187;38821 B11520.167;28470 B11520.198;38282 B11520.170;37053 B11520.218;38821 B11520.171;31404 B11520.210;38821 B11520.174;38821 B11520.191;40909 B11520.175"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09504 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-6681897) 33554432, degreeTerms% "09504 1;09505 -1;18204 -1;20106 -1;20114 -1;21098 -1;24862 -1;28446 -1;28455 -1;31386 -1;27402 -1;28451 -1;31296 -1;31388 -1;28461 -1;37042 -1;38269 -1;38810 -1;27405 -1;31304 -2;28469 -2;31401 -2;38279 -2;37054 -1;38822 -2;38272 -1;38814 -2;40910 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09505 B11520.219;18204 B11520.144;20106 B11520.145;20114 B11520.146;21098 B11520.147;24862 B11520.148;28446 B11520.149;28455 B11520.150;31386 B11520.151;27402 B11520.152;28451 B11520.153;31296 B11520.220;31388 B11520.221;28461 B11520.156;37042 B11520.157;38269 B11520.158;38810 B11520.159;27405 B11520.160;31304 B11520.222;28469 B11520.162;31401 B11520.223;28469 B11520.164;38279 B11520.165;37054 B11520.166;38822 B11520.167;31304 B11520.168;38272 B11520.224;38279 B11520.201;38814 B11520.171;31401 B11520.172;38814 B11520.173;38822 B11520.202;40910 B11520.175"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09504 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-771807) 4194304, degreeTerms% "09504 1;09506 -1;18205 -1;20106 -1;20107 -1;21098 -1;27407 -1;28446 -1;31295 -1;31386 -1;24860 -1;28451 -2;28447 -2;31388 -2;37042 -2;38275 -1;38810 -2;27402 -1;31304 -1;28461 -1;31401 -1;31296 -1;38279 -1;38269 -1;38822 -1;38272 -1;38814 -2;40910 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09506 B11520.219;18205 B11520.225;20106 B11520.145;20107 B11520.177;21098 B11520.147;27407 B11520.178;28446 B11520.149;31295 B11520.179;31386 B11520.151;24860 B11520.226;28451 B11520.153;28447 B11520.181;31388 B11520.221;28447 B11520.182;37042 B11520.157;38275 B11520.217;38810 B11520.159;27402 B11520.184;31304 B11520.222;28461 B11520.185;31401 B11520.223;31296 B11520.186;38279 B11520.165;38269 B11520.204;38822 B11520.167;28451 B11520.188;38272 B11520.224;37042 B11520.227;38814 B11520.171;31388 B11520.190;38814 B11520.173;38810 B11520.228;40910 B11520.175"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09504 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-11384389) 33554432, degreeTerms% "09504 1;09507 -1;18213 -1;20114 -1;20107 -1;21098 -1;27418 -1;28455 -2;31295 -2;31386 -2;27407 -1;31296 -1;28447 -1;31388 -1;38269 -2;38275 -1;38810 -2;24862 -1;28469 -1;28461 -1;31401 -1;37054 -1;38822 -2;28446 -1;38279 -1;37042 -1;38814 -1;40910 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09507 B11520.219;18213 B11520.229;20114 B11520.146;20107 B11520.177;21098 B11520.147;27418 B11520.193;28455 B11520.150;31295 B11520.179;31386 B11520.151;27407 B11520.194;31296 B11520.220;28447 B11520.181;31388 B11520.221;31295 B11520.195;38269 B11520.158;38275 B11520.217;38810 B11520.159;24862 B11520.230;28469 B11520.162;28461 B11520.185;31401 B11520.223;28455 B11520.197;37054 B11520.166;38269 B11520.204;38822 B11520.167;28446 B11520.198;38279 B11520.201;37042 B11520.227;38814 B11520.171;31386 B11520.199;38822 B11520.202;38810 B11520.228;40910 B11520.175"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09504 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-11384389) 33554432, degreeTerms% "09504 1;09507 -1;18213 -1;24862 -1;27407 -1;28446 -1;27418 -1;28455 -2;31295 -2;31386 -2;20107 -1;28461 -1;28447 -1;37042 -1;38269 -2;38275 -1;38810 -2;20114 -1;28469 -1;31296 -1;38279 -1;37054 -1;38822 -2;21098 -1;31401 -1;31388 -1;38814 -1;40910 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09507 B11520.219;18213 B11520.229;20114 B11520.146;20107 B11520.177;21098 B11520.147;27418 B11520.193;28455 B11520.150;31295 B11520.179;31386 B11520.151;27407 B11520.194;31296 B11520.220;28447 B11520.181;31388 B11520.221;31295 B11520.195;38269 B11520.158;38275 B11520.217;38810 B11520.159;24862 B11520.230;28469 B11520.162;28461 B11520.185;31401 B11520.223;28455 B11520.197;37054 B11520.166;38269 B11520.204;38822 B11520.167;28446 B11520.198;38279 B11520.201;37042 B11520.227;38814 B11520.171;31386 B11520.199;38822 B11520.202;38810 B11520.228;40910 B11520.175"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09504 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-771807) 4194304, degreeTerms% "09504 1;09506 -1;18205 -1;27402 -1;24860 -1;28451 -2;27407 -1;31296 -1;28447 -2;31388 -2;20107 -1;28461 -1;37042 -2;31295 -1;38269 -1;38275 -1;38810 -2;20106 -1;31304 -1;38272 -1;28446 -1;38279 -1;38814 -2;21098 -1;31401 -1;31386 -1;38822 -1;40910 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09506 B11520.219;18205 B11520.225;20106 B11520.145;20107 B11520.177;21098 B11520.147;27407 B11520.178;28446 B11520.149;31295 B11520.179;31386 B11520.151;24860 B11520.226;28451 B11520.153;28447 B11520.181;31388 B11520.221;28447 B11520.182;37042 B11520.157;38275 B11520.217;38810 B11520.159;27402 B11520.184;31304 B11520.222;28461 B11520.185;31401 B11520.223;31296 B11520.186;38279 B11520.165;38269 B11520.204;38822 B11520.167;28451 B11520.188;38272 B11520.224;37042 B11520.227;38814 B11520.171;31388 B11520.190;38814 B11520.173;38810 B11520.228;40910 B11520.175"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09504 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-6681897) 33554432, degreeTerms% "09504 1;09505 -1;18204 -1;27405 -1;27402 -1;31304 -2;24862 -1;28469 -2;28461 -1;31401 -2;20114 -1;31296 -1;38279 -2;28455 -1;37054 -1;38269 -1;38822 -2;20106 -1;28451 -1;38272 -1;28446 -1;37042 -1;38814 -2;21098 -1;31388 -1;31386 -1;38810 -1;40910 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09505 B11520.219;18204 B11520.144;20106 B11520.145;20114 B11520.146;21098 B11520.147;24862 B11520.148;28446 B11520.149;28455 B11520.150;31386 B11520.151;27402 B11520.152;28451 B11520.153;31296 B11520.220;31388 B11520.221;28461 B11520.156;37042 B11520.157;38269 B11520.158;38810 B11520.159;27405 B11520.160;31304 B11520.222;28469 B11520.162;31401 B11520.223;28469 B11520.164;38279 B11520.165;37054 B11520.166;38822 B11520.167;31304 B11520.168;38272 B11520.224;38279 B11520.201;38814 B11520.171;31401 B11520.172;38814 B11520.173;38822 B11520.202;40910 B11520.175"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09508 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-841363) 67108864, degreeTerms% "09508 1;09512 -1;18216 -1;20117 -1;20135 -1;21100 -1;24886 -1;28478 -2;28533 -1;31407 -2;27419 -1;31310 -1;32632 -1;37055 -1;38287 -1;38832 -1;27519 -1;31635 -1;29109 -1;31748 -1;34940 -1;38353 -2;37261 -1;38966 -2;38256 -1;38875 -1;39183 -1;40938 -1;41042 -1;41105 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09512 B11520.231;18216 B11520.232;20117 B11520.233;20135 B11520.234;21100 B11520.235;24886 B11520.236;28478 B11520.237;28533 B11520.238;31407 B11520.239;27419 B11520.240;28478 B11520.241;31310 B11520.242;31407 B11520.243;32632 B11520.244;37055 B11520.245;38287 B11520.246;38832 B11520.247;27519 B11520.248;31635 B11520.249;29109 B11520.250;31748 B11520.251;34940 B11520.252;38353 B11520.253;37261 B11520.254;38966 B11520.255;38256 B11520.256;38353 B11520.257;38875 B11520.258;38966 B11520.259;39183 B11520.260;40938 B11520.261;41042 B11520.262;41105 B11520.263"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09508 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-841363) 67108864, degreeTerms% "09508 1;09512 -1;18216 -1;20117 -1;20135 -1;21100 -1;27419 -1;28478 -2;31310 -1;31407 -2;24886 -1;28533 -1;32632 -1;37055 -1;38287 -1;38832 -1;27519 -1;31635 -1;29109 -1;31748 -1;38256 -1;38353 -2;38875 -1;38966 -2;34940 -1;37261 -1;39183 -1;40938 -1;41042 -1;41105 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09512 B11520.231;18216 B11520.232;20117 B11520.233;20135 B11520.234;21100 B11520.235;24886 B11520.236;28478 B11520.237;28533 B11520.238;31407 B11520.239;27419 B11520.240;28478 B11520.241;31310 B11520.242;31407 B11520.243;32632 B11520.244;37055 B11520.245;38287 B11520.246;38832 B11520.247;27519 B11520.248;31635 B11520.249;29109 B11520.250;31748 B11520.251;34940 B11520.252;38353 B11520.253;37261 B11520.254;38966 B11520.255;38256 B11520.256;38353 B11520.257;38875 B11520.258;38966 B11520.259;39183 B11520.260;40938 B11520.261;41042 B11520.262;41105 B11520.263"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09508 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1156087) 33554432, degreeTerms% "09508 1;09511 -1;18624 -1;20135 -2;21100 -1;28256 -2;28533 -2;31310 -2;31407 -2;38233 -1;38287 -2;38832 -1;27296 -1;29109 -2;31748 -1;37205 -2;37261 -2;38875 -2;38966 -2;40976 -1;41042 -2;41105 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09511 B11520.264;18624 B11520.265;20135 B11520.234;20135 B11520.266;21100 B11520.235;28256 B11520.267;28533 B11520.238;31310 B11520.268;31407 B11520.239;28256 B11520.269;31310 B11520.242;28533 B11520.270;31407 B11520.243;38233 B11520.271;38287 B11520.246;38287 B11520.272;38832 B11520.247;27296 B11520.273;29109 B11520.250;29109 B11520.274;31748 B11520.251;37205 B11520.275;37261 B11520.254;38875 B11520.276;38966 B11520.255;37205 B11520.277;38875 B11520.258;37261 B11520.278;38966 B11520.259;40976 B11520.279;41042 B11520.262;41042 B11520.280;41105 B11520.263"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09508 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-771639) 67108864, degreeTerms% "09508 1;09510 -1;22175 -1;24886 -1;27419 -1;28478 -1;28256 -1;28533 -1;31310 -1;31407 -1;23662 -1;32632 -2;37055 -1;38233 -1;38287 -2;38832 -1;28477 -1;34940 -1;38256 -1;38353 -1;37205 -1;37261 -1;38875 -1;38966 -1;33335 -1;39183 -2;40938 -1;40976 -1;41042 -2;41105 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09510 B11520.231;22175 B11520.281;24886 B11520.236;27419 B11520.282;28478 B11520.237;28256 B11520.267;28533 B11520.238;31310 B11520.268;31407 B11520.239;23662 B11520.283;32632 B11520.244;32632 B11520.284;37055 B11520.245;38233 B11520.271;38287 B11520.246;38287 B11520.272;38832 B11520.247;28477 B11520.285;34940 B11520.252;38256 B11520.286;38353 B11520.253;37205 B11520.275;37261 B11520.254;38875 B11520.276;38966 B11520.255;33335 B11520.287;39183 B11520.260;39183 B11520.288;40938 B11520.261;40976 B11520.279;41042 B11520.262;41042 B11520.280;41105 B11520.263"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09508 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-771639) 67108864, degreeTerms% "09508 1;09510 -1;22175 -1;27419 -1;24886 -1;28478 -1;28256 -1;31310 -1;28533 -1;31407 -1;23662 -1;32632 -2;37055 -1;38233 -1;38287 -2;38832 -1;28477 -1;38256 -1;34940 -1;38353 -1;37205 -1;38875 -1;37261 -1;38966 -1;33335 -1;39183 -2;40938 -1;40976 -1;41042 -2;41105 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09510 B11520.231;22175 B11520.281;24886 B11520.236;27419 B11520.282;28478 B11520.237;28256 B11520.267;28533 B11520.238;31310 B11520.268;31407 B11520.239;23662 B11520.283;32632 B11520.244;32632 B11520.284;37055 B11520.245;38233 B11520.271;38287 B11520.246;38287 B11520.272;38832 B11520.247;28477 B11520.285;34940 B11520.252;38256 B11520.286;38353 B11520.253;37205 B11520.275;37261 B11520.254;38875 B11520.276;38966 B11520.255;33335 B11520.287;39183 B11520.260;39183 B11520.288;40938 B11520.261;40976 B11520.279;41042 B11520.262;41042 B11520.280;41105 B11520.263"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09508 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-718235) 67108864, degreeTerms% "09508 1;09509 -1;25637 -1;27519 -2;31635 -1;27296 -1;29109 -2;31748 -1;28477 -2;34940 -2;38256 -2;38353 -2;37205 -2;37261 -2;38875 -2;38966 -2;33335 -1;39183 -2;40938 -1;40976 -1;41042 -2;41105 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09509 B11520.264;25637 B11520.289;27519 B11520.248;27519 B11520.290;31635 B11520.249;27296 B11520.273;29109 B11520.250;29109 B11520.274;31748 B11520.251;28477 B11520.285;34940 B11520.252;38256 B11520.286;38353 B11520.253;37205 B11520.275;37261 B11520.254;38875 B11520.276;38966 B11520.255;28477 B11520.291;38256 B11520.256;34940 B11520.292;38353 B11520.257;37205 B11520.277;38875 B11520.258;37261 B11520.278;38966 B11520.259;33335 B11520.287;39183 B11520.260;39183 B11520.288;40938 B11520.261;40976 B11520.279;41042 B11520.262;41042 B11520.280;41105 B11520.263"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09513 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2465469) 33554432, degreeTerms% "09513 1;09519 -1;18217 -1;20118 -1;20137 -1;21102 -1;24887 -1;28480 -1;28536 -1;31409 -1;27420 -1;28482 -1;31313 -1;31412 -1;32617 -1;37056 -1;38289 -1;38834 -1;27521 -1;31637 -1;29112 -1;31751 -1;34935 -1;38356 -1;37263 -1;38968 -1;38262 -1;38360 -1;38884 -1;38975 -1;39158 -1;40939 -1;41043 -1;41106 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09519 B11520.264;18217 B11520.232;20118 B11520.233;20137 B11520.234;21102 B11520.235;24887 B11520.236;28480 B11520.237;28536 B11520.238;31409 B11520.239;27420 B11520.240;28482 B11520.241;31313 B11520.242;31412 B11520.243;32617 B11520.244;37056 B11520.245;38289 B11520.246;38834 B11520.247;27521 B11520.248;31637 B11520.249;29112 B11520.250;31751 B11520.251;34935 B11520.252;38356 B11520.253;37263 B11520.254;38968 B11520.255;38262 B11520.256;38360 B11520.257;38884 B11520.258;38975 B11520.259;39158 B11520.260;40939 B11520.261;41043 B11520.262;41106 B11520.263"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows11648
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11664

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09513 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1006073) 16777216, degreeTerms% "09513 1;09518 -1;18220 -1;20118 -1;20140 -1;21102 -1;27423 -1;28480 -1;31311 -1;31409 -1;24890 -1;28482 -1;28540 -1;31412 -1;32593 -1;37056 -1;38291 -1;38834 -1;27526 -1;31637 -1;29114 -1;31751 -1;38258 -1;38356 -1;38877 -1;38968 -1;34943 -1;38360 -1;37269 -1;38975 -1;39141 -1;40939 -1;41045 -1;41106 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09518 B11520.264;18220 B11520.293;20118 B11520.233;20140 B11520.266;21102 B11520.235;27423 B11520.282;28480 B11520.237;31311 B11520.268;31409 B11520.239;24890 B11520.294;28482 B11520.241;28540 B11520.270;31412 B11520.243;32593 B11520.284;37056 B11520.245;38291 B11520.272;38834 B11520.247;27526 B11520.290;31637 B11520.249;29114 B11520.274;31751 B11520.251;38258 B11520.286;38356 B11520.253;38877 B11520.276;38968 B11520.255;34943 B11520.292;38360 B11520.257;37269 B11520.278;38975 B11520.259;39141 B11520.288;40939 B11520.261;41045 B11520.280;41106 B11520.263"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09513 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4578943) 67108864, degreeTerms% "09513 1;09517 -1;18626 -1;20137 -1;20140 -1;21102 -1;28258 -1;28536 -1;31311 -1;31409 -1;28262 -1;31313 -1;28540 -1;31412 -1;38234 -1;38289 -1;38291 -1;38834 -1;27298 -1;29112 -1;29114 -1;31751 -1;37207 -1;37263 -1;38877 -1;38968 -1;37213 -1;38884 -1;37269 -1;38975 -1;40977 -1;41043 -1;41045 -1;41106 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09517 B11520.264;18626 B11520.265;20137 B11520.234;20140 B11520.266;21102 B11520.235;28258 B11520.267;28536 B11520.238;31311 B11520.268;31409 B11520.239;28262 B11520.269;31313 B11520.242;28540 B11520.270;31412 B11520.243;38234 B11520.271;38289 B11520.246;38291 B11520.272;38834 B11520.247;27298 B11520.273;29112 B11520.250;29114 B11520.274;31751 B11520.251;37207 B11520.275;37263 B11520.254;38877 B11520.276;38968 B11520.255;37213 B11520.277;38884 B11520.258;37269 B11520.278;38975 B11520.259;40977 B11520.279;41043 B11520.262;41045 B11520.280;41106 B11520.263"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09513 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4110071) 67108864, degreeTerms% "09513 1;09516 -1;22168 -1;24887 -1;27423 -1;28480 -1;28258 -1;28536 -1;31311 -1;31409 -1;23652 -1;32617 -1;32593 -1;37056 -1;38234 -1;38289 -1;38291 -1;38834 -1;28474 -1;34935 -1;38258 -1;38356 -1;37207 -1;37263 -1;38877 -1;38968 -1;33314 -1;39158 -1;39141 -1;40939 -1;40977 -1;41043 -1;41045 -1;41106 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09516 B11520.264;22168 B11520.281;24887 B11520.236;27423 B11520.282;28480 B11520.237;28258 B11520.267;28536 B11520.238;31311 B11520.268;31409 B11520.239;23652 B11520.295;32617 B11520.244;32593 B11520.284;37056 B11520.245;38234 B11520.271;38289 B11520.246;38291 B11520.272;38834 B11520.247;28474 B11520.285;34935 B11520.252;38258 B11520.286;38356 B11520.253;37207 B11520.275;37263 B11520.254;38877 B11520.276;38968 B11520.255;33314 B11520.296;39158 B11520.260;39141 B11520.288;40939 B11520.261;40977 B11520.279;41043 B11520.262;41045 B11520.280;41106 B11520.263"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09513 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-790761) 16777216, degreeTerms% "09513 1;09515 -1;22150 -1;27420 -1;24890 -1;28482 -1;28262 -1;31313 -1;28540 -1;31412 -1;23652 -1;32617 -1;32593 -1;37056 -1;38234 -1;38289 -1;38291 -1;38834 -1;28441 -1;38262 -1;34943 -1;38360 -1;37213 -1;38884 -1;37269 -1;38975 -1;33314 -1;39158 -1;39141 -1;40939 -1;40977 -1;41043 -1;41045 -1;41106 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09515 B11520.264;22150 B11520.297;27420 B11520.240;24890 B11520.294;28482 B11520.241;28262 B11520.269;31313 B11520.242;28540 B11520.270;31412 B11520.243;23652 B11520.295;32617 B11520.244;32593 B11520.284;37056 B11520.245;38234 B11520.271;38289 B11520.246;38291 B11520.272;38834 B11520.247;28441 B11520.291;38262 B11520.256;34943 B11520.292;38360 B11520.257;37213 B11520.277;38884 B11520.258;37269 B11520.278;38975 B11520.259;33314 B11520.296;39158 B11520.260;39141 B11520.288;40939 B11520.261;40977 B11520.279;41043 B11520.262;41045 B11520.280;41106 B11520.263"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09513 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5388109) 67108864, degreeTerms% "09513 1;09514 -1;25638 -1;27521 -1;27526 -1;31637 -1;27298 -1;29112 -1;29114 -1;31751 -1;28474 -1;34935 -1;38258 -1;38356 -1;37207 -1;37263 -1;38877 -1;38968 -1;28441 -1;38262 -1;34943 -1;38360 -1;37213 -1;38884 -1;37269 -1;38975 -1;33314 -1;39158 -1;39141 -1;40939 -1;40977 -1;41043 -1;41045 -1;41106 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09514 B11520.264;25638 B11520.289;27521 B11520.248;27526 B11520.290;31637 B11520.249;27298 B11520.273;29112 B11520.250;29114 B11520.274;31751 B11520.251;28474 B11520.285;34935 B11520.252;38258 B11520.286;38356 B11520.253;37207 B11520.275;37263 B11520.254;38877 B11520.276;38968 B11520.255;28441 B11520.291;38262 B11520.256;34943 B11520.292;38360 B11520.257;37213 B11520.277;38884 B11520.258;37269 B11520.278;38975 B11520.259;33314 B11520.296;39158 B11520.260;39141 B11520.288;40939 B11520.261;40977 B11520.279;41043 B11520.262;41045 B11520.280;41106 B11520.263"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09520 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2196783) 67108864, degreeTerms% "09520 1;09526 -1;18218 -1;20119 -1;20136 -1;21103 -1;24888 -1;28481 -1;28535 -1;31410 -1;27422 -1;28484 -1;31314 -1;31413 -1;32633 -1;37058 -1;38290 -1;38835 -1;27511 -1;31636 -1;29110 -1;31750 -1;34929 -1;38355 -1;37262 -1;38967 -1;38263 -1;38361 -1;38885 -1;38976 -1;39176 -1;40940 -1;41044 -1;41107 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09526 B11520.264;18218 B11520.232;20119 B11520.233;20136 B11520.234;21103 B11520.235;24888 B11520.236;28481 B11520.237;28535 B11520.238;31410 B11520.239;27422 B11520.240;28484 B11520.241;31314 B11520.242;31413 B11520.243;32633 B11520.244;37058 B11520.245;38290 B11520.246;38835 B11520.247;27511 B11520.248;31636 B11520.249;29110 B11520.250;31750 B11520.251;34929 B11520.252;38355 B11520.253;37262 B11520.254;38967 B11520.255;38263 B11520.256;38361 B11520.257;38885 B11520.258;38976 B11520.259;39176 B11520.260;40940 B11520.261;41044 B11520.262;41107 B11520.263"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09520 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-765257) 16777216, degreeTerms% "09520 1;09525 -1;18221 -1;20119 -1;20141 -1;21103 -1;27424 -1;28481 -1;31312 -1;31410 -1;24893 -1;28484 -1;28541 -1;31413 -1;32635 -1;37058 -1;38292 -1;38835 -1;27524 -1;31636 -1;29113 -1;31750 -1;38257 -1;38355 -1;38876 -1;38967 -1;34945 -1;38361 -1;37270 -1;38976 -1;39185 -1;40940 -1;41046 -1;41107 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09525 B11520.264;18221 B11520.293;20119 B11520.233;20141 B11520.266;21103 B11520.235;27424 B11520.282;28481 B11520.237;31312 B11520.268;31410 B11520.239;24893 B11520.294;28484 B11520.241;28541 B11520.270;31413 B11520.243;32635 B11520.284;37058 B11520.245;38292 B11520.272;38835 B11520.247;27524 B11520.290;31636 B11520.249;29113 B11520.274;31750 B11520.251;38257 B11520.286;38355 B11520.253;38876 B11520.276;38967 B11520.255;34945 B11520.292;38361 B11520.257;37270 B11520.278;38976 B11520.259;39185 B11520.288;40940 B11520.261;41046 B11520.280;41107 B11520.263"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09520 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-5102973) 67108864, degreeTerms% "09520 1;09524 -1;18625 -1;20136 -1;20141 -1;21103 -1;28257 -1;28535 -1;31312 -1;31410 -1;28263 -1;31314 -1;28541 -1;31413 -1;38235 -1;38290 -1;38292 -1;38835 -1;27297 -1;29110 -1;29113 -1;31750 -1;37206 -1;37262 -1;38876 -1;38967 -1;37214 -1;38885 -1;37270 -1;38976 -1;40978 -1;41044 -1;41046 -1;41107 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09524 B11520.264;18625 B11520.265;20136 B11520.234;20141 B11520.266;21103 B11520.235;28257 B11520.267;28535 B11520.238;31312 B11520.268;31410 B11520.239;28263 B11520.269;31314 B11520.242;28541 B11520.270;31413 B11520.243;38235 B11520.271;38290 B11520.246;38292 B11520.272;38835 B11520.247;27297 B11520.273;29110 B11520.250;29113 B11520.274;31750 B11520.251;37206 B11520.298;37262 B11520.254;38876 B11520.276;38967 B11520.255;37214 B11520.277;38885 B11520.258;37270 B11520.278;38976 B11520.259;40978 B11520.279;41044 B11520.262;41046 B11520.280;41107 B11520.263"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09520 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2289777) 33554432, degreeTerms% "09520 1;09523 -1;22176 -1;24888 -1;27424 -1;28481 -1;28257 -1;28535 -1;31312 -1;31410 -1;23663 -1;32633 -1;32635 -1;37058 -1;38235 -1;38290 -1;38292 -1;38835 -1;28462 -1;34929 -1;38257 -1;38355 -1;37206 -1;37262 -1;38876 -1;38967 -1;33332 -1;39176 -1;39185 -1;40940 -1;40978 -1;41044 -1;41046 -1;41107 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09523 B11520.264;22176 B11520.281;24888 B11520.236;27424 B11520.282;28481 B11520.237;28257 B11520.267;28535 B11520.238;31312 B11520.268;31410 B11520.239;23663 B11520.283;32633 B11520.244;32635 B11520.284;37058 B11520.245;38235 B11520.271;38290 B11520.246;38292 B11520.272;38835 B11520.247;28462 B11520.285;34929 B11520.252;38257 B11520.286;38355 B11520.253;37206 B11520.298;37262 B11520.254;38876 B11520.276;38967 B11520.255;33332 B11520.287;39176 B11520.260;39185 B11520.288;40940 B11520.261;40978 B11520.279;41044 B11520.262;41046 B11520.280;41107 B11520.263"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09520 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-954069) 33554432, degreeTerms% "09520 1;09522 -1;22177 -1;27422 -1;24893 -1;28484 -1;28263 -1;31314 -1;28541 -1;31413 -1;23663 -1;32633 -1;32635 -1;37058 -1;38235 -1;38290 -1;38292 -1;38835 -1;28467 -1;38263 -1;34945 -1;38361 -1;37214 -1;38885 -1;37270 -1;38976 -1;33332 -1;39176 -1;39185 -1;40940 -1;40978 -1;41044 -1;41046 -1;41107 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09522 B11520.264;22177 B11520.297;27422 B11520.240;24893 B11520.294;28484 B11520.241;28263 B11520.269;31314 B11520.242;28541 B11520.270;31413 B11520.243;23663 B11520.283;32633 B11520.244;32635 B11520.284;37058 B11520.245;38235 B11520.271;38290 B11520.246;38292 B11520.272;38835 B11520.247;28467 B11520.291;38263 B11520.256;34945 B11520.292;38361 B11520.257;37214 B11520.277;38885 B11520.258;37270 B11520.278;38976 B11520.259;33332 B11520.287;39176 B11520.260;39185 B11520.288;40940 B11520.261;40978 B11520.279;41044 B11520.262;41046 B11520.280;41107 B11520.263"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09520 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2597985) 33554432, degreeTerms% "09520 1;09521 -1;25625 -1;27511 -1;27524 -1;31636 -1;27297 -1;29110 -1;29113 -1;31750 -1;28462 -1;34929 -1;38257 -1;38355 -1;37206 -1;37262 -1;38876 -1;38967 -1;28467 -1;38263 -1;34945 -1;38361 -1;37214 -1;38885 -1;37270 -1;38976 -1;33332 -1;39176 -1;39185 -1;40940 -1;40978 -1;41044 -1;41046 -1;41107 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09521 B11520.264;25625 B11520.289;27511 B11520.248;27524 B11520.290;31636 B11520.249;27297 B11520.273;29110 B11520.250;29113 B11520.274;31750 B11520.251;28462 B11520.285;34929 B11520.252;38257 B11520.286;38355 B11520.253;37206 B11520.298;37262 B11520.254;38876 B11520.276;38967 B11520.255;28467 B11520.291;38263 B11520.256;34945 B11520.292;38361 B11520.257;37214 B11520.277;38885 B11520.258;37270 B11520.278;38976 B11520.259;33332 B11520.287;39176 B11520.260;39185 B11520.288;40940 B11520.261;40978 B11520.279;41044 B11520.262;41046 B11520.280;41107 B11520.263"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09527 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2182563) 67108864, degreeTerms% "09527 1;09533 -1;18222 -1;20120 -1;20138 -1;21105 -1;24891 -1;28485 -1;28537 -1;31415 -1;27427 -1;28486 -1;31316 -1;31416 -1;32610 -1;37060 -1;38296 -1;38838 -1;27522 -1;31629 -1;29094 -1;31740 -1;34942 -1;38357 -1;37265 -1;38970 -1;38260 -1;38358 -1;38880 -1;38971 -1;39150 -1;40941 -1;41047 -1;41108 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09533 B11520.264;18222 B11520.232;20120 B11520.233;20138 B11520.234;21105 B11520.235;24891 B11520.236;28485 B11520.237;28537 B11520.238;31415 B11520.239;27427 B11520.240;28486 B11520.241;31316 B11520.242;31416 B11520.243;32610 B11520.244;37060 B11520.245;38296 B11520.246;38838 B11520.247;27522 B11520.248;31629 B11520.249;29094 B11520.250;31740 B11520.251;34942 B11520.252;38357 B11520.253;37265 B11520.254;38970 B11520.255;38260 B11520.256;38358 B11520.257;38880 B11520.258;38971 B11520.259;39150 B11520.260;40941 B11520.261;41047 B11520.262;41108 B11520.263"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09527 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3824633) 67108864, degreeTerms% "09527 1;09532 -1;18223 -1;20120 -1;20139 -1;21105 -1;27425 -1;28485 -1;31315 -1;31415 -1;24894 -1;28486 -1;28539 -1;31416 -1;32628 -1;37060 -1;38297 -1;38838 -1;27523 -1;31629 -1;29102 -1;31740 -1;38259 -1;38357 -1;38879 -1;38970 -1;34947 -1;38358 -1;37266 -1;38971 -1;39171 -1;40941 -1;41048 -1;41108 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09532 B11520.264;18223 B11520.293;20120 B11520.233;20139 B11520.266;21105 B11520.235;27425 B11520.282;28485 B11520.237;31315 B11520.268;31415 B11520.239;24894 B11520.294;28486 B11520.241;28539 B11520.270;31416 B11520.243;32628 B11520.284;37060 B11520.245;38297 B11520.272;38838 B11520.247;27523 B11520.290;31629 B11520.249;29102 B11520.274;31740 B11520.251;38259 B11520.286;38357 B11520.253;38879 B11520.276;38970 B11520.255;34947 B11520.292;38358 B11520.257;37266 B11520.278;38971 B11520.259;39171 B11520.288;40941 B11520.261;41048 B11520.280;41108 B11520.263"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09527 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1108761) 67108864, degreeTerms% "09527 1;09531 -1;18615 -1;20138 -1;20139 -1;21105 -1;28259 -1;28537 -1;31315 -1;31415 -1;28261 -1;31316 -1;28539 -1;31416 -1;38237 -1;38296 -1;38297 -1;38838 -1;27293 -1;29094 -1;29102 -1;31740 -1;37209 -1;37265 -1;38879 -1;38970 -1;37210 -1;38880 -1;37266 -1;38971 -1;40979 -1;41047 -1;41048 -1;41108 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09531 B11520.264;18615 B11520.265;20138 B11520.234;20139 B11520.266;21105 B11520.235;28259 B11520.267;28537 B11520.238;31315 B11520.268;31415 B11520.239;28261 B11520.269;31316 B11520.242;28539 B11520.270;31416 B11520.243;38237 B11520.271;38296 B11520.246;38297 B11520.272;38838 B11520.247;27293 B11520.299;29094 B11520.250;29102 B11520.274;31740 B11520.251;37209 B11520.275;37265 B11520.254;38879 B11520.276;38970 B11520.255;37210 B11520.277;38880 B11520.258;37266 B11520.278;38971 B11520.259;40979 B11520.279;41047 B11520.262;41048 B11520.280;41108 B11520.263"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09527 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-6794995) 67108864, degreeTerms% "09527 1;09530 -1;22157 -1;24891 -1;27425 -1;28485 -1;28259 -1;28537 -1;31315 -1;31415 -1;23659 -1;32610 -1;32628 -1;37060 -1;38237 -1;38296 -1;38297 -1;38838 -1;28449 -1;34942 -1;38259 -1;38357 -1;37209 -1;37265 -1;38879 -1;38970 -1;33328 -1;39150 -1;39171 -1;40941 -1;40979 -1;41047 -1;41048 -1;41108 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09530 B11520.264;22157 B11520.281;24891 B11520.236;27425 B11520.282;28485 B11520.237;28259 B11520.267;28537 B11520.238;31315 B11520.268;31415 B11520.239;23659 B11520.283;32610 B11520.244;32628 B11520.284;37060 B11520.245;38237 B11520.271;38296 B11520.246;38297 B11520.272;38838 B11520.247;28449 B11520.285;34942 B11520.252;38259 B11520.286;38357 B11520.253;37209 B11520.275;37265 B11520.254;38879 B11520.276;38970 B11520.255;33328 B11520.287;39150 B11520.260;39171 B11520.288;40941 B11520.261;40979 B11520.279;41047 B11520.262;41048 B11520.280;41108 B11520.263"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09527 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-8614323) 67108864, degreeTerms% "09527 1;09529 -1;22172 -1;27427 -1;24894 -1;28486 -1;28261 -1;31316 -1;28539 -1;31416 -1;23659 -1;32610 -1;32628 -1;37060 -1;38237 -1;38296 -1;38297 -1;38838 -1;28476 -1;38260 -1;34947 -1;38358 -1;37210 -1;38880 -1;37266 -1;38971 -1;33328 -1;39150 -1;39171 -1;40941 -1;40979 -1;41047 -1;41048 -1;41108 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09529 B11520.264;22172 B11520.297;27427 B11520.240;24894 B11520.294;28486 B11520.241;28261 B11520.269;31316 B11520.242;28539 B11520.270;31416 B11520.243;23659 B11520.283;32610 B11520.244;32628 B11520.284;37060 B11520.245;38237 B11520.271;38296 B11520.246;38297 B11520.272;38838 B11520.247;28476 B11520.291;38260 B11520.256;34947 B11520.292;38358 B11520.257;37210 B11520.277;38880 B11520.258;37266 B11520.278;38971 B11520.259;33328 B11520.287;39150 B11520.260;39171 B11520.288;40941 B11520.261;40979 B11520.279;41047 B11520.262;41048 B11520.280;41108 B11520.263"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows11664
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11680

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09527 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4015777) 33554432, degreeTerms% "09527 1;09528 -1;25634 -1;27522 -1;27523 -1;31629 -1;27293 -1;29094 -1;29102 -1;31740 -1;28449 -1;34942 -1;38259 -1;38357 -1;37209 -1;37265 -1;38879 -1;38970 -1;28476 -1;38260 -1;34947 -1;38358 -1;37210 -1;38880 -1;37266 -1;38971 -1;33328 -1;39150 -1;39171 -1;40941 -1;40979 -1;41047 -1;41048 -1;41108 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09528 B11520.264;25634 B11520.289;27522 B11520.248;27523 B11520.290;31629 B11520.249;27293 B11520.299;29094 B11520.250;29102 B11520.274;31740 B11520.251;28449 B11520.285;34942 B11520.252;38259 B11520.286;38357 B11520.253;37209 B11520.275;37265 B11520.254;38879 B11520.276;38970 B11520.255;28476 B11520.291;38260 B11520.256;34947 B11520.292;38358 B11520.257;37210 B11520.277;38880 B11520.258;37266 B11520.278;38971 B11520.259;33328 B11520.287;39150 B11520.260;39171 B11520.288;40941 B11520.261;40979 B11520.279;41047 B11520.262;41048 B11520.280;41108 B11520.263"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09534 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (842555) 33554432, degreeTerms% "09534 1;09540 -1;18224 -1;20121 -1;20148 -1;21115 -1;24895 -1;28497 -1;28560 -1;31428 -1;27419 -1;28512 -1;31331 -1;31452 -1;32614 -1;37061 -1;38308 -1;38850 -1;27534 -1;31646 -1;29127 -1;31765 -1;34934 -1;38371 -1;37280 -1;38987 -1;38256 -1;38389 -1;38909 -1;39029 -1;39153 -1;40942 -1;41049 -1;41109 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09540 B11520.264;18224 B11520.232;20121 B11520.233;20148 B11520.234;21115 B11520.235;24895 B11520.236;28497 B11520.237;28560 B11520.238;31428 B11520.239;27419 B11520.300;28512 B11520.241;31331 B11520.242;31452 B11520.243;32614 B11520.244;37061 B11520.245;38308 B11520.246;38850 B11520.247;27534 B11520.248;31646 B11520.249;29127 B11520.250;31765 B11520.251;34934 B11520.252;38371 B11520.253;37280 B11520.254;38987 B11520.255;38256 B11520.301;38389 B11520.257;38909 B11520.302;39029 B11520.259;39153 B11520.260;40942 B11520.261;41049 B11520.262;41109 B11520.263"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09534 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (555207) 67108864, degreeTerms% "09534 1;09539 -1;18242 -1;20121 -1;20163 -1;21115 -1;27435 -1;28497 -1;31318 -1;31428 -1;24916 -1;28512 -1;28582 -1;31452 -1;32587 -1;37061 -1;38325 -1;38850 -1;27554 -1;31646 -1;29134 -1;31765 -1;38274 -1;38371 -1;38895 -1;38987 -1;34952 -1;38389 -1;37313 -1;39029 -1;39134 -1;40942 -1;41060 -1;41109 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09539 B11520.264;18242 B11520.293;20121 B11520.233;20163 B11520.266;21115 B11520.235;27435 B11520.282;28497 B11520.237;31318 B11520.268;31428 B11520.239;24916 B11520.294;28512 B11520.241;28582 B11520.270;31452 B11520.243;32587 B11520.284;37061 B11520.245;38325 B11520.272;38850 B11520.247;27554 B11520.290;31646 B11520.249;29134 B11520.274;31765 B11520.251;38274 B11520.286;38371 B11520.253;38895 B11520.276;38987 B11520.255;34952 B11520.292;38389 B11520.257;37313 B11520.278;39029 B11520.259;39134 B11520.288;40942 B11520.261;41060 B11520.280;41109 B11520.263"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09534 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5117075) 33554432, degreeTerms% "09534 1;09538 -1;18631 -1;20148 -1;20163 -1;21115 -1;28272 -1;28560 -1;31318 -1;31428 -1;28277 -1;31331 -1;28582 -1;31452 -1;38238 -1;38308 -1;38325 -1;38850 -1;27300 -1;29127 -1;29134 -1;31765 -1;37215 -1;37280 -1;38895 -1;38987 -1;37223 -1;38909 -1;37313 -1;39029 -1;40980 -1;41049 -1;41060 -1;41109 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09538 B11520.264;18631 B11520.265;20148 B11520.234;20163 B11520.266;21115 B11520.235;28272 B11520.267;28560 B11520.238;31318 B11520.268;31428 B11520.239;28277 B11520.269;31331 B11520.242;28582 B11520.270;31452 B11520.243;38238 B11520.271;38308 B11520.246;38325 B11520.272;38850 B11520.247;27300 B11520.273;29127 B11520.250;29134 B11520.274;31765 B11520.251;37215 B11520.298;37280 B11520.254;38895 B11520.276;38987 B11520.255;37223 B11520.303;38909 B11520.302;37313 B11520.278;39029 B11520.259;40980 B11520.279;41049 B11520.262;41060 B11520.280;41109 B11520.263"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09534 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-325001) 33554432, degreeTerms% "09534 1;09537 -1;22166 -1;24895 -1;27435 -1;28497 -1;28272 -1;28560 -1;31318 -1;31428 -1;23648 -1;32614 -1;32587 -1;37061 -1;38238 -1;38308 -1;38325 -1;38850 -1;28472 -1;34934 -1;38274 -1;38371 -1;37215 -1;37280 -1;38895 -1;38987 -1;33305 -1;39153 -1;39134 -1;40942 -1;40980 -1;41049 -1;41060 -1;41109 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09537 B11520.264;22166 B11520.281;24895 B11520.236;27435 B11520.282;28497 B11520.237;28272 B11520.267;28560 B11520.238;31318 B11520.268;31428 B11520.239;23648 B11520.295;32614 B11520.244;32587 B11520.284;37061 B11520.245;38238 B11520.271;38308 B11520.246;38325 B11520.272;38850 B11520.247;28472 B11520.285;34934 B11520.252;38274 B11520.286;38371 B11520.253;37215 B11520.298;37280 B11520.254;38895 B11520.276;38987 B11520.255;33305 B11520.296;39153 B11520.260;39134 B11520.288;40942 B11520.261;40980 B11520.279;41049 B11520.262;41060 B11520.280;41109 B11520.263"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09534 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1310593) 67108864, degreeTerms% "09534 1;09536 -1;22145 -1;27419 -1;24916 -1;28512 -1;28277 -1;31331 -1;28582 -1;31452 -1;23648 -1;32614 -1;32587 -1;37061 -1;38238 -1;38308 -1;38325 -1;38850 -1;28433 -1;38256 -1;34952 -1;38389 -1;37223 -1;38909 -1;37313 -1;39029 -1;33305 -1;39153 -1;39134 -1;40942 -1;40980 -1;41049 -1;41060 -1;41109 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09536 B11520.264;22145 B11520.297;27419 B11520.300;24916 B11520.294;28512 B11520.241;28277 B11520.269;31331 B11520.242;28582 B11520.270;31452 B11520.243;23648 B11520.295;32614 B11520.244;32587 B11520.284;37061 B11520.245;38238 B11520.271;38308 B11520.246;38325 B11520.272;38850 B11520.247;28433 B11520.291;38256 B11520.301;34952 B11520.292;38389 B11520.257;37223 B11520.303;38909 B11520.302;37313 B11520.278;39029 B11520.259;33305 B11520.296;39153 B11520.260;39134 B11520.288;40942 B11520.261;40980 B11520.279;41049 B11520.262;41060 B11520.280;41109 B11520.263"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09534 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2780827) 33554432, degreeTerms% "09534 1;09535 -1;25639 -1;27534 -1;27554 -1;31646 -1;27300 -1;29127 -1;29134 -1;31765 -1;28472 -1;34934 -1;38274 -1;38371 -1;37215 -1;37280 -1;38895 -1;38987 -1;28433 -1;38256 -1;34952 -1;38389 -1;37223 -1;38909 -1;37313 -1;39029 -1;33305 -1;39153 -1;39134 -1;40942 -1;40980 -1;41049 -1;41060 -1;41109 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09535 B11520.264;25639 B11520.289;27534 B11520.248;27554 B11520.290;31646 B11520.249;27300 B11520.273;29127 B11520.250;29134 B11520.274;31765 B11520.251;28472 B11520.285;34934 B11520.252;38274 B11520.286;38371 B11520.253;37215 B11520.298;37280 B11520.254;38895 B11520.276;38987 B11520.255;28433 B11520.291;38256 B11520.301;34952 B11520.292;38389 B11520.257;37223 B11520.303;38909 B11520.302;37313 B11520.278;39029 B11520.259;33305 B11520.296;39153 B11520.260;39134 B11520.288;40942 B11520.261;40980 B11520.279;41049 B11520.262;41060 B11520.280;41109 B11520.263"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09541 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-401893) 67108864, degreeTerms% "09541 1;09547 -1;18225 -1;20122 -1;20143 -1;21116 -1;24896 -1;28498 -1;28553 -1;31429 -1;27421 -1;28514 -1;31333 -1;31453 -1;32618 -1;37063 -1;38309 -1;38851 -1;27513 -1;31641 -1;29118 -1;31761 -1;34928 -1;38365 -1;37272 -1;38978 -1;38261 -1;38390 -1;38906 -1;39030 -1;39156 -1;40943 -1;41050 -1;41110 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09547 B11520.264;18225 B11520.232;20122 B11520.233;20143 B11520.234;21116 B11520.235;24896 B11520.236;28498 B11520.237;28553 B11520.238;31429 B11520.239;27421 B11520.300;28514 B11520.241;31333 B11520.242;31453 B11520.243;32618 B11520.244;37063 B11520.245;38309 B11520.246;38851 B11520.247;27513 B11520.248;31641 B11520.249;29118 B11520.250;31761 B11520.251;34928 B11520.252;38365 B11520.253;37272 B11520.254;38978 B11520.255;38261 B11520.301;38390 B11520.257;38906 B11520.302;39030 B11520.259;39156 B11520.260;40943 B11520.261;41050 B11520.262;41110 B11520.263"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09541 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1470191) 67108864, degreeTerms% "09541 1;09546 -1;18243 -1;20122 -1;20164 -1;21116 -1;27436 -1;28498 -1;31319 -1;31429 -1;24919 -1;28514 -1;28583 -1;31453 -1;32596 -1;37063 -1;38326 -1;38851 -1;27551 -1;31641 -1;29132 -1;31761 -1;38267 -1;38365 -1;38887 -1;38978 -1;34954 -1;38390 -1;37314 -1;39030 -1;39143 -1;40943 -1;41061 -1;41110 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09546 B11520.264;18243 B11520.293;20122 B11520.233;20164 B11520.266;21116 B11520.235;27436 B11520.282;28498 B11520.237;31319 B11520.268;31429 B11520.239;24919 B11520.294;28514 B11520.241;28583 B11520.270;31453 B11520.243;32596 B11520.284;37063 B11520.245;38326 B11520.272;38851 B11520.247;27551 B11520.290;31641 B11520.249;29132 B11520.274;31761 B11520.251;38267 B11520.286;38365 B11520.253;38887 B11520.276;38978 B11520.255;34954 B11520.292;38390 B11520.257;37314 B11520.278;39030 B11520.259;39143 B11520.288;40943 B11520.261;41061 B11520.280;41110 B11520.263"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09541 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4611669) 67108864, degreeTerms% "09541 1;09545 -1;18628 -1;20143 -1;20164 -1;21116 -1;28266 -1;28553 -1;31319 -1;31429 -1;28278 -1;31333 -1;28583 -1;31453 -1;38239 -1;38309 -1;38326 -1;38851 -1;27298 -1;29118 -1;29132 -1;31761 -1;37207 -1;37272 -1;38887 -1;38978 -1;37221 -1;38906 -1;37314 -1;39030 -1;40981 -1;41050 -1;41061 -1;41110 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09545 B11520.264;18628 B11520.265;20143 B11520.234;20164 B11520.266;21116 B11520.235;28266 B11520.267;28553 B11520.238;31319 B11520.268;31429 B11520.239;28278 B11520.269;31333 B11520.242;28583 B11520.270;31453 B11520.243;38239 B11520.271;38309 B11520.246;38326 B11520.272;38851 B11520.247;27298 B11520.299;29118 B11520.250;29132 B11520.274;31761 B11520.251;37207 B11520.298;37272 B11520.254;38887 B11520.276;38978 B11520.255;37221 B11520.304;38906 B11520.302;37314 B11520.278;39030 B11520.259;40981 B11520.279;41050 B11520.262;41061 B11520.280;41110 B11520.263"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09541 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1375021) 67108864, degreeTerms% "09541 1;09544 -1;22169 -1;24896 -1;27436 -1;28498 -1;28266 -1;28553 -1;31319 -1;31429 -1;23654 -1;32618 -1;32596 -1;37063 -1;38239 -1;38309 -1;38326 -1;38851 -1;28460 -1;34928 -1;38267 -1;38365 -1;37207 -1;37272 -1;38887 -1;38978 -1;33312 -1;39156 -1;39143 -1;40943 -1;40981 -1;41050 -1;41061 -1;41110 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09544 B11520.264;22169 B11520.281;24896 B11520.236;27436 B11520.282;28498 B11520.237;28266 B11520.267;28553 B11520.238;31319 B11520.268;31429 B11520.239;23654 B11520.295;32618 B11520.244;32596 B11520.284;37063 B11520.245;38239 B11520.271;38309 B11520.246;38326 B11520.272;38851 B11520.247;28460 B11520.285;34928 B11520.252;38267 B11520.286;38365 B11520.253;37207 B11520.298;37272 B11520.254;38887 B11520.276;38978 B11520.255;33312 B11520.296;39156 B11520.260;39143 B11520.288;40943 B11520.261;40981 B11520.279;41050 B11520.262;41061 B11520.280;41110 B11520.263"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09541 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1950013) 67108864, degreeTerms% "09541 1;09543 -1;22152 -1;27421 -1;24919 -1;28514 -1;28278 -1;31333 -1;28583 -1;31453 -1;23654 -1;32618 -1;32596 -1;37063 -1;38239 -1;38309 -1;38326 -1;38851 -1;28437 -1;38261 -1;34954 -1;38390 -1;37221 -1;38906 -1;37314 -1;39030 -1;33312 -1;39156 -1;39143 -1;40943 -1;40981 -1;41050 -1;41061 -1;41110 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09543 B11520.264;22152 B11520.297;27421 B11520.300;24919 B11520.294;28514 B11520.241;28278 B11520.269;31333 B11520.242;28583 B11520.270;31453 B11520.243;23654 B11520.295;32618 B11520.244;32596 B11520.284;37063 B11520.245;38239 B11520.271;38309 B11520.246;38326 B11520.272;38851 B11520.247;28437 B11520.291;38261 B11520.301;34954 B11520.292;38390 B11520.257;37221 B11520.304;38906 B11520.302;37314 B11520.278;39030 B11520.259;33312 B11520.296;39156 B11520.260;39143 B11520.288;40943 B11520.261;40981 B11520.279;41050 B11520.262;41061 B11520.280;41110 B11520.263"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09541 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1523845) 67108864, degreeTerms% "09541 1;09542 -1;25626 -1;27513 -1;27551 -1;31641 -1;27298 -1;29118 -1;29132 -1;31761 -1;28460 -1;34928 -1;38267 -1;38365 -1;37207 -1;37272 -1;38887 -1;38978 -1;28437 -1;38261 -1;34954 -1;38390 -1;37221 -1;38906 -1;37314 -1;39030 -1;33312 -1;39156 -1;39143 -1;40943 -1;40981 -1;41050 -1;41061 -1;41110 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09542 B11520.264;25626 B11520.289;27513 B11520.248;27551 B11520.290;31641 B11520.249;27298 B11520.299;29118 B11520.250;29132 B11520.274;31761 B11520.251;28460 B11520.285;34928 B11520.252;38267 B11520.286;38365 B11520.253;37207 B11520.298;37272 B11520.254;38887 B11520.276;38978 B11520.255;28437 B11520.291;38261 B11520.301;34954 B11520.292;38390 B11520.257;37221 B11520.304;38906 B11520.302;37314 B11520.278;39030 B11520.259;33312 B11520.296;39156 B11520.260;39143 B11520.288;40943 B11520.261;40981 B11520.279;41050 B11520.262;41061 B11520.280;41110 B11520.263"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09548 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-694655) 16777216, degreeTerms% "09548 1;09552 -1;18227 -1;20123 -1;20153 -1;21117 -1;24898 -1;28499 -2;28564 -1;31431 -2;27425 -1;31320 -1;32590 -1;37064 -1;38310 -1;38852 -1;27539 -1;31647 -1;29129 -1;31766 -1;34937 -1;38375 -2;37286 -1;38994 -2;38259 -1;38900 -1;39136 -1;40944 -1;41051 -1;41111 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09552 B11520.231;18227 B11520.232;20123 B11520.233;20153 B11520.234;21117 B11520.235;24898 B11520.236;28499 B11520.237;28564 B11520.238;31431 B11520.239;27425 B11520.300;28499 B11520.241;31320 B11520.242;31431 B11520.243;32590 B11520.244;37064 B11520.245;38310 B11520.246;38852 B11520.247;27539 B11520.248;31647 B11520.249;29129 B11520.250;31766 B11520.251;34937 B11520.252;38375 B11520.253;37286 B11520.254;38994 B11520.255;38259 B11520.301;38375 B11520.257;38900 B11520.258;38994 B11520.259;39136 B11520.260;40944 B11520.261;41051 B11520.262;41111 B11520.263"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09548 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-694655) 16777216, degreeTerms% "09548 1;09552 -1;18227 -1;20123 -1;20153 -1;21117 -1;27425 -1;28499 -2;31320 -1;31431 -2;24898 -1;28564 -1;32590 -1;37064 -1;38310 -1;38852 -1;27539 -1;31647 -1;29129 -1;31766 -1;38259 -1;38375 -2;38900 -1;38994 -2;34937 -1;37286 -1;39136 -1;40944 -1;41051 -1;41111 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09552 B11520.231;18227 B11520.232;20123 B11520.233;20153 B11520.234;21117 B11520.235;24898 B11520.236;28499 B11520.237;28564 B11520.238;31431 B11520.239;27425 B11520.300;28499 B11520.241;31320 B11520.242;31431 B11520.243;32590 B11520.244;37064 B11520.245;38310 B11520.246;38852 B11520.247;27539 B11520.248;31647 B11520.249;29129 B11520.250;31766 B11520.251;34937 B11520.252;38375 B11520.253;37286 B11520.254;38994 B11520.255;38259 B11520.301;38375 B11520.257;38900 B11520.258;38994 B11520.259;39136 B11520.260;40944 B11520.261;41051 B11520.262;41111 B11520.263"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09548 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-12051649) 67108864, degreeTerms% "09548 1;09551 -1;18632 -1;20153 -2;21117 -1;28274 -2;28564 -2;31320 -2;31431 -2;38240 -1;38310 -2;38852 -1;27301 -1;29129 -2;31766 -1;37218 -2;37286 -2;38900 -2;38994 -2;40982 -1;41051 -2;41111 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09551 B11520.264;18632 B11520.265;20153 B11520.234;20153 B11520.266;21117 B11520.235;28274 B11520.267;28564 B11520.238;31320 B11520.268;31431 B11520.239;28274 B11520.269;31320 B11520.242;28564 B11520.270;31431 B11520.243;38240 B11520.271;38310 B11520.246;38310 B11520.272;38852 B11520.247;27301 B11520.273;29129 B11520.250;29129 B11520.274;31766 B11520.251;37218 B11520.298;37286 B11520.254;38900 B11520.276;38994 B11520.255;37218 B11520.303;38900 B11520.258;37286 B11520.278;38994 B11520.259;40982 B11520.279;41051 B11520.262;41051 B11520.280;41111 B11520.263"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows11680
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11696

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09548 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4944605) 67108864, degreeTerms% "09548 1;09550 -1;22148 -1;24898 -1;27425 -1;28499 -1;28274 -1;28564 -1;31320 -1;31431 -1;23650 -1;32590 -2;37064 -1;38240 -1;38310 -2;38852 -1;28439 -1;34937 -1;38259 -1;38375 -1;37218 -1;37286 -1;38900 -1;38994 -1;33308 -1;39136 -2;40944 -1;40982 -1;41051 -2;41111 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09550 B11520.231;22148 B11520.281;24898 B11520.236;27425 B11520.305;28499 B11520.237;28274 B11520.267;28564 B11520.238;31320 B11520.268;31431 B11520.239;23650 B11520.283;32590 B11520.244;32590 B11520.284;37064 B11520.245;38240 B11520.271;38310 B11520.246;38310 B11520.272;38852 B11520.247;28439 B11520.285;34937 B11520.252;38259 B11520.306;38375 B11520.253;37218 B11520.298;37286 B11520.254;38900 B11520.276;38994 B11520.255;33308 B11520.287;39136 B11520.260;39136 B11520.288;40944 B11520.261;40982 B11520.279;41051 B11520.262;41051 B11520.280;41111 B11520.263"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09548 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4944605) 67108864, degreeTerms% "09548 1;09550 -1;22148 -1;27425 -1;24898 -1;28499 -1;28274 -1;31320 -1;28564 -1;31431 -1;23650 -1;32590 -2;37064 -1;38240 -1;38310 -2;38852 -1;28439 -1;38259 -1;34937 -1;38375 -1;37218 -1;38900 -1;37286 -1;38994 -1;33308 -1;39136 -2;40944 -1;40982 -1;41051 -2;41111 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09550 B11520.231;22148 B11520.281;24898 B11520.236;27425 B11520.305;28499 B11520.237;28274 B11520.267;28564 B11520.238;31320 B11520.268;31431 B11520.239;23650 B11520.283;32590 B11520.244;32590 B11520.284;37064 B11520.245;38240 B11520.271;38310 B11520.246;38310 B11520.272;38852 B11520.247;28439 B11520.285;34937 B11520.252;38259 B11520.306;38375 B11520.253;37218 B11520.298;37286 B11520.254;38900 B11520.276;38994 B11520.255;33308 B11520.287;39136 B11520.260;39136 B11520.288;40944 B11520.261;40982 B11520.279;41051 B11520.262;41051 B11520.280;41111 B11520.263"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09548 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1049697) 33554432, degreeTerms% "09548 1;09549 -1;25640 -1;27539 -2;31647 -1;27301 -1;29129 -2;31766 -1;28439 -2;34937 -2;38259 -2;38375 -2;37218 -2;37286 -2;38900 -2;38994 -2;33308 -1;39136 -2;40944 -1;40982 -1;41051 -2;41111 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09549 B11520.264;25640 B11520.289;27539 B11520.248;27539 B11520.290;31647 B11520.249;27301 B11520.273;29129 B11520.250;29129 B11520.274;31766 B11520.251;28439 B11520.285;34937 B11520.252;38259 B11520.306;38375 B11520.253;37218 B11520.298;37286 B11520.254;38900 B11520.276;38994 B11520.255;28439 B11520.291;38259 B11520.301;34937 B11520.292;38375 B11520.257;37218 B11520.303;38900 B11520.258;37286 B11520.278;38994 B11520.259;33308 B11520.287;39136 B11520.260;39136 B11520.288;40944 B11520.261;40982 B11520.279;41051 B11520.262;41051 B11520.280;41111 B11520.263"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09553 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-903459) 33554432, degreeTerms% "09553 1;09559 -1;18228 -1;20124 -1;20154 -1;21118 -1;24901 -1;28501 -1;28565 -1;31432 -1;27426 -1;28506 -1;31326 -1;31439 -1;32620 -1;37066 -1;38311 -1;38853 -1;27537 -1;31644 -1;29128 -1;31763 -1;34938 -1;38376 -1;37287 -1;38995 -1;38264 -1;38369 -1;38893 -1;38985 -1;39160 -1;40945 -1;41052 -1;41112 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09559 B11520.264;18228 B11520.232;20124 B11520.233;20154 B11520.234;21118 B11520.235;24901 B11520.236;28501 B11520.237;28565 B11520.238;31432 B11520.239;27426 B11520.300;28506 B11520.241;31326 B11520.242;31439 B11520.243;32620 B11520.244;37066 B11520.245;38311 B11520.246;38853 B11520.247;27537 B11520.248;31644 B11520.307;29128 B11520.250;31763 B11520.308;34938 B11520.252;38376 B11520.253;37287 B11520.254;38995 B11520.255;38264 B11520.301;38369 B11520.257;38893 B11520.258;38985 B11520.259;39160 B11520.260;40945 B11520.261;41052 B11520.262;41112 B11520.263"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09553 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1196673) 33554432, degreeTerms% "09553 1;09558 -1;18233 -1;20124 -1;20146 -1;21118 -1;27432 -1;28501 -1;31321 -1;31432 -1;24905 -1;28506 -1;28557 -1;31439 -1;32594 -1;37066 -1;38318 -1;38853 -1;27518 -1;31644 -1;29120 -1;31763 -1;38278 -1;38376 -1;38901 -1;38995 -1;34931 -1;38369 -1;37278 -1;38985 -1;39139 -1;40945 -1;41056 -1;41112 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09558 B11520.264;18233 B11520.293;20124 B11520.233;20146 B11520.266;21118 B11520.235;27432 B11520.305;28501 B11520.237;31321 B11520.268;31432 B11520.239;24905 B11520.294;28506 B11520.241;28557 B11520.270;31439 B11520.243;32594 B11520.284;37066 B11520.245;38318 B11520.272;38853 B11520.247;27518 B11520.290;31644 B11520.307;29120 B11520.274;31763 B11520.308;38278 B11520.286;38376 B11520.253;38901 B11520.276;38995 B11520.255;34931 B11520.292;38369 B11520.257;37278 B11520.278;38985 B11520.259;39139 B11520.288;40945 B11520.261;41056 B11520.280;41112 B11520.263"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09553 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-8397931) 33554432, degreeTerms% "09553 1;09557 -1;18630 -1;20154 -1;20146 -1;21118 -1;28275 -1;28565 -1;31321 -1;31432 -1;28269 -1;31326 -1;28557 -1;31439 -1;38241 -1;38311 -1;38318 -1;38853 -1;27299 -1;29128 -1;29120 -1;31763 -1;37219 -1;37287 -1;38901 -1;38995 -1;37212 -1;38893 -1;37278 -1;38985 -1;40983 -1;41052 -1;41056 -1;41112 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09557 B11520.264;18630 B11520.309;20154 B11520.234;20146 B11520.266;21118 B11520.235;28275 B11520.267;28565 B11520.238;31321 B11520.268;31432 B11520.239;28269 B11520.269;31326 B11520.242;28557 B11520.270;31439 B11520.243;38241 B11520.271;38311 B11520.246;38318 B11520.272;38853 B11520.247;27299 B11520.310;29128 B11520.250;29120 B11520.274;31763 B11520.308;37219 B11520.298;37287 B11520.254;38901 B11520.276;38995 B11520.255;37212 B11520.303;38893 B11520.258;37278 B11520.278;38985 B11520.259;40983 B11520.279;41052 B11520.262;41056 B11520.280;41112 B11520.263"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09553 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-5124347) 67108864, degreeTerms% "09553 1;09556 -1;22170 -1;24901 -1;27432 -1;28501 -1;28275 -1;28565 -1;31321 -1;31432 -1;23653 -1;32620 -1;32594 -1;37066 -1;38241 -1;38311 -1;38318 -1;38853 -1;28465 -1;34938 -1;38278 -1;38376 -1;37219 -1;37287 -1;38901 -1;38995 -1;33311 -1;39160 -1;39139 -1;40945 -1;40983 -1;41052 -1;41056 -1;41112 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09556 B11520.264;22170 B11520.281;24901 B11520.236;27432 B11520.305;28501 B11520.237;28275 B11520.267;28565 B11520.238;31321 B11520.268;31432 B11520.239;23653 B11520.295;32620 B11520.244;32594 B11520.284;37066 B11520.245;38241 B11520.271;38311 B11520.246;38318 B11520.272;38853 B11520.247;28465 B11520.285;34938 B11520.252;38278 B11520.286;38376 B11520.253;37219 B11520.298;37287 B11520.254;38901 B11520.276;38995 B11520.255;33311 B11520.296;39160 B11520.260;39139 B11520.288;40945 B11520.261;40983 B11520.279;41052 B11520.262;41056 B11520.280;41112 B11520.263"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09553 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-269469) 4194304, degreeTerms% "09553 1;09555 -1;22151 -1;27426 -1;24905 -1;28506 -1;28269 -1;31326 -1;28557 -1;31439 -1;23653 -1;32620 -1;32594 -1;37066 -1;38241 -1;38311 -1;38318 -1;38853 -1;28436 -1;38264 -1;34931 -1;38369 -1;37212 -1;38893 -1;37278 -1;38985 -1;33311 -1;39160 -1;39139 -1;40945 -1;40983 -1;41052 -1;41056 -1;41112 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09555 B11520.264;22151 B11520.297;27426 B11520.300;24905 B11520.294;28506 B11520.241;28269 B11520.269;31326 B11520.242;28557 B11520.270;31439 B11520.243;23653 B11520.295;32620 B11520.244;32594 B11520.284;37066 B11520.245;38241 B11520.271;38311 B11520.246;38318 B11520.272;38853 B11520.247;28436 B11520.291;38264 B11520.301;34931 B11520.292;38369 B11520.257;37212 B11520.303;38893 B11520.258;37278 B11520.278;38985 B11520.259;33311 B11520.296;39160 B11520.260;39139 B11520.288;40945 B11520.261;40983 B11520.279;41052 B11520.262;41056 B11520.280;41112 B11520.263"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09553 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-15531157) 67108864, degreeTerms% "09553 1;09554 -1;25627 -1;27537 -1;27518 -1;31644 -1;27299 -1;29128 -1;29120 -1;31763 -1;28465 -1;34938 -1;38278 -1;38376 -1;37219 -1;37287 -1;38901 -1;38995 -1;28436 -1;38264 -1;34931 -1;38369 -1;37212 -1;38893 -1;37278 -1;38985 -1;33311 -1;39160 -1;39139 -1;40945 -1;40983 -1;41052 -1;41056 -1;41112 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09554 B11520.264;25627 B11520.311;27537 B11520.248;27518 B11520.290;31644 B11520.307;27299 B11520.310;29128 B11520.250;29120 B11520.274;31763 B11520.308;28465 B11520.285;34938 B11520.252;38278 B11520.286;38376 B11520.253;37219 B11520.298;37287 B11520.254;38901 B11520.276;38995 B11520.255;28436 B11520.291;38264 B11520.301;34931 B11520.292;38369 B11520.257;37212 B11520.303;38893 B11520.258;37278 B11520.278;38985 B11520.259;33311 B11520.296;39160 B11520.260;39139 B11520.288;40945 B11520.261;40983 B11520.279;41052 B11520.262;41056 B11520.280;41112 B11520.263"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09560 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-153269) 67108864, degreeTerms% "09560 1;09566 -1;18229 -1;20125 -1;20150 -1;21120 -1;24899 -1;28502 -1;28561 -1;31434 -1;27427 -1;28516 -1;31336 -1;31456 -1;32607 -1;37068 -1;38315 -1;38857 -1;27535 -1;31631 -1;29097 -1;31743 -1;34936 -1;38372 -1;37282 -1;38989 -1;38260 -1;38384 -1;38899 -1;39015 -1;39145 -1;40946 -1;41053 -1;41113 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09566 B11520.264;18229 B11520.232;20125 B11520.233;20150 B11520.234;21120 B11520.235;24899 B11520.236;28502 B11520.237;28561 B11520.238;31434 B11520.239;27427 B11520.300;28516 B11520.241;31336 B11520.242;31456 B11520.243;32607 B11520.244;37068 B11520.245;38315 B11520.246;38857 B11520.247;27535 B11520.248;31631 B11520.249;29097 B11520.250;31743 B11520.251;34936 B11520.252;38372 B11520.253;37282 B11520.254;38989 B11520.255;38260 B11520.301;38384 B11520.257;38899 B11520.302;39015 B11520.259;39145 B11520.260;40946 B11520.261;41053 B11520.262;41113 B11520.263"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09560 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (2693755) 67108864, degreeTerms% "09560 1;09565 -1;18245 -1;20125 -1;20161 -1;21120 -1;27437 -1;28502 -1;31322 -1;31434 -1;24920 -1;28516 -1;28579 -1;31456 -1;32592 -1;37068 -1;38331 -1;38857 -1;27548 -1;31631 -1;29107 -1;31743 -1;38275 -1;38372 -1;38889 -1;38989 -1;34956 -1;38384 -1;37304 -1;39015 -1;39138 -1;40946 -1;41063 -1;41113 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09565 B11520.264;18245 B11520.293;20125 B11520.233;20161 B11520.266;21120 B11520.235;27437 B11520.282;28502 B11520.237;31322 B11520.268;31434 B11520.239;24920 B11520.294;28516 B11520.241;28579 B11520.270;31456 B11520.243;32592 B11520.284;37068 B11520.245;38331 B11520.272;38857 B11520.247;27548 B11520.290;31631 B11520.249;29107 B11520.274;31743 B11520.251;38275 B11520.286;38372 B11520.253;38889 B11520.312;38989 B11520.255;34956 B11520.292;38384 B11520.257;37304 B11520.278;39015 B11520.259;39138 B11520.288;40946 B11520.261;41063 B11520.280;41113 B11520.263"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09560 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-14162311) 67108864, degreeTerms% "09560 1;09564 -1;18617 -1;20150 -1;20161 -1;21120 -1;28261 -1;28561 -1;31322 -1;31434 -1;28274 -1;31336 -1;28579 -1;31456 -1;38243 -1;38315 -1;38331 -1;38857 -1;27294 -1;29097 -1;29107 -1;31743 -1;37210 -1;37282 -1;38889 -1;38989 -1;37218 -1;38899 -1;37304 -1;39015 -1;40984 -1;41053 -1;41063 -1;41113 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09564 B11520.264;18617 B11520.265;20150 B11520.234;20161 B11520.266;21120 B11520.235;28261 B11520.313;28561 B11520.238;31322 B11520.268;31434 B11520.239;28274 B11520.314;31336 B11520.242;28579 B11520.270;31456 B11520.243;38243 B11520.271;38315 B11520.246;38331 B11520.272;38857 B11520.247;27294 B11520.299;29097 B11520.250;29107 B11520.274;31743 B11520.251;37210 B11520.315;37282 B11520.254;38889 B11520.312;38989 B11520.255;37218 B11520.304;38899 B11520.302;37304 B11520.278;39015 B11520.259;40984 B11520.279;41053 B11520.262;41063 B11520.280;41113 B11520.263"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09560 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-7474441) 67108864, degreeTerms% "09560 1;09563 -1;22155 -1;24899 -1;27437 -1;28502 -1;28261 -1;28561 -1;31322 -1;31434 -1;23651 -1;32607 -1;32592 -1;37068 -1;38243 -1;38315 -1;38331 -1;38857 -1;28447 -1;34936 -1;38275 -1;38372 -1;37210 -1;37282 -1;38889 -1;38989 -1;33310 -1;39145 -1;39138 -1;40946 -1;40984 -1;41053 -1;41063 -1;41113 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09563 B11520.264;22155 B11520.281;24899 B11520.236;27437 B11520.282;28502 B11520.237;28261 B11520.313;28561 B11520.238;31322 B11520.268;31434 B11520.239;23651 B11520.295;32607 B11520.244;32592 B11520.284;37068 B11520.245;38243 B11520.271;38315 B11520.246;38331 B11520.272;38857 B11520.247;28447 B11520.285;34936 B11520.252;38275 B11520.286;38372 B11520.253;37210 B11520.315;37282 B11520.254;38889 B11520.312;38989 B11520.255;33310 B11520.296;39145 B11520.260;39138 B11520.288;40946 B11520.261;40984 B11520.279;41053 B11520.262;41063 B11520.280;41113 B11520.263"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09560 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3748977) 67108864, degreeTerms% "09560 1;09562 -1;22149 -1;27427 -1;24920 -1;28516 -1;28274 -1;31336 -1;28579 -1;31456 -1;23651 -1;32607 -1;32592 -1;37068 -1;38243 -1;38315 -1;38331 -1;38857 -1;28440 -1;38260 -1;34956 -1;38384 -1;37218 -1;38899 -1;37304 -1;39015 -1;33310 -1;39145 -1;39138 -1;40946 -1;40984 -1;41053 -1;41063 -1;41113 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09562 B11520.264;22149 B11520.297;27427 B11520.300;24920 B11520.294;28516 B11520.241;28274 B11520.314;31336 B11520.242;28579 B11520.270;31456 B11520.243;23651 B11520.295;32607 B11520.244;32592 B11520.284;37068 B11520.245;38243 B11520.271;38315 B11520.246;38331 B11520.272;38857 B11520.247;28440 B11520.291;38260 B11520.301;34956 B11520.292;38384 B11520.257;37218 B11520.304;38899 B11520.302;37304 B11520.278;39015 B11520.259;33310 B11520.296;39145 B11520.260;39138 B11520.288;40946 B11520.261;40984 B11520.279;41053 B11520.262;41063 B11520.280;41113 B11520.263"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09560 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-17134509) 67108864, degreeTerms% "09560 1;09561 -1;25635 -1;27535 -1;27548 -1;31631 -1;27294 -1;29097 -1;29107 -1;31743 -1;28447 -1;34936 -1;38275 -1;38372 -1;37210 -1;37282 -1;38889 -1;38989 -1;28440 -1;38260 -1;34956 -1;38384 -1;37218 -1;38899 -1;37304 -1;39015 -1;33310 -1;39145 -1;39138 -1;40946 -1;40984 -1;41053 -1;41063 -1;41113 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09561 B11520.264;25635 B11520.289;27535 B11520.248;27548 B11520.290;31631 B11520.249;27294 B11520.299;29097 B11520.250;29107 B11520.274;31743 B11520.251;28447 B11520.285;34936 B11520.252;38275 B11520.286;38372 B11520.253;37210 B11520.315;37282 B11520.254;38889 B11520.312;38989 B11520.255;28440 B11520.291;38260 B11520.301;34956 B11520.292;38384 B11520.257;37218 B11520.304;38899 B11520.302;37304 B11520.278;39015 B11520.259;33310 B11520.296;39145 B11520.260;39138 B11520.288;40946 B11520.261;40984 B11520.279;41053 B11520.262;41063 B11520.280;41113 B11520.263"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09567 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-752097) 33554432, degreeTerms% "09567 1;09573 -1;18230 -1;20126 -1;20151 -1;21121 -1;24902 -1;28503 -1;28563 -1;31435 -1;27423 -1;28515 -1;31334 -1;31455 -1;32616 -1;37070 -1;38316 -1;38858 -1;27536 -1;31633 -1;29105 -1;31746 -1;34939 -1;38373 -1;37283 -1;38990 -1;38258 -1;38380 -1;38892 -1;39009 -1;39155 -1;40947 -1;41054 -1;41114 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09573 B11520.264;18230 B11520.232;20126 B11520.233;20151 B11520.234;21121 B11520.235;24902 B11520.236;28503 B11520.237;28563 B11520.238;31435 B11520.239;27423 B11520.300;28515 B11520.241;31334 B11520.242;31455 B11520.243;32616 B11520.244;37070 B11520.245;38316 B11520.246;38858 B11520.247;27536 B11520.248;31633 B11520.307;29105 B11520.250;31746 B11520.308;34939 B11520.252;38373 B11520.253;37283 B11520.254;38990 B11520.255;38258 B11520.301;38380 B11520.257;38892 B11520.302;39009 B11520.259;39155 B11520.260;40947 B11520.261;41054 B11520.262;41114 B11520.263"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows11696
end
