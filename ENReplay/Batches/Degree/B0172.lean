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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10944
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P043
public import ENReplay.Keys.P045
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows11008

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03219 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3590935) 67108864, degreeTerms% "03219 1;03226 -1;06795 -1;12964 -1;10721 -2;14860 -2;14007 -1;15507 -1;08109 -1;14494 -1;11578 -2;15199 -2;14375 -1;15678 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03226 B10944.124;06795 B10944.154;08109 B10944.151;10721 B10944.144;11578 B10944.145;10721 B10944.155;11578 B10944.153;14007 B10944.148;14375 B10944.149;12964 B10944.127;14494 B10944.128;14860 B10944.131;15199 B10944.132;14860 B10944.135;15199 B10944.136;15507 B10944.139;15678 B10944.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09088 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-377031) 8388608, degreeTerms% "09088 1;09093 -1;17851 -1;19726 -2;21026 -1;22916 -1;27052 -2;31150 -1;22924 -1;27063 -2;31159 -1;30456 -1;36863 -2;38034 -1;34784 -1;35265 -2;36011 -1;38455 -1;39201 -2;39953 -1;38463 -1;39212 -2;39962 -1;40346 -1;40445 -2;40535 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09093 B10944.156;17851 B10944.157;19726 B10944.158;19726 B10944.159;21026 B10944.160;22916 B10944.161;27052 B10944.162;27052 B10944.163;31150 B10944.164;22924 B10944.165;27063 B10944.166;27063 B10944.167;31159 B10944.168;30456 B10944.169;36863 B10944.170;36863 B10944.171;38034 B10944.172;34784 B10944.173;35265 B10944.174;35265 B10944.175;36011 B10944.176;38455 B10944.177;39201 B10944.178;39201 B10944.179;39953 B10944.180;38463 B10944.181;39212 B10944.182;39212 B10944.183;39962 B10944.184;40346 B10944.185;40445 B10944.186;40445 B10944.187;40535 B10944.188"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09088 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (405809) 33554432, degreeTerms% "09088 1;09092 -1;18877 -1;19726 -1;20931 -1;21026 -1;26597 -1;27052 -1;30975 -1;31150 -1;26607 -1;27063 -1;30983 -1;31159 -1;35146 -1;36863 -1;38010 -1;38034 -1;34952 -1;35265 -1;35887 -1;36011 -1;39123 -1;39201 -1;39892 -1;39953 -1;39134 -1;39212 -1;39901 -1;39962 -1;40390 -1;40445 -1;40489 -1;40535 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09092 B10944.189;18877 B10944.190;19726 B10944.158;20931 B10944.191;21026 B10944.160;26597 B10944.192;27052 B10944.162;30975 B10944.193;31150 B10944.164;26607 B10944.194;27063 B10944.166;30983 B10944.195;31159 B10944.168;35146 B10944.196;36863 B10944.170;38010 B10944.197;38034 B10944.172;34952 B10944.198;35265 B10944.174;35887 B10944.199;36011 B10944.176;39123 B10944.200;39201 B10944.178;39892 B10944.201;39953 B10944.180;39134 B10944.202;39212 B10944.182;39901 B10944.203;39962 B10944.184;40390 B10944.204;40445 B10944.186;40489 B10944.205;40535 B10944.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (405809) 33554432, degreeTerms% "09088 1;09092 -1;18877 -1;19726 -1;20931 -1;21026 -1;26597 -1;27052 -1;30975 -1;31150 -1;26607 -1;27063 -1;30983 -1;31159 -1;35146 -1;36863 -1;38010 -1;38034 -1;34952 -1;35265 -1;35887 -1;36011 -1;39123 -1;39201 -1;39892 -1;39953 -1;39134 -1;39212 -1;39901 -1;39962 -1;40390 -1;40445 -1;40489 -1;40535 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09088 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-177617) 33554432, degreeTerms% "09088 1;09091 -1;21927 -1;22916 -1;26597 -2;27052 -2;30975 -1;31150 -1;25310 -1;30456 -1;35146 -2;36863 -2;38010 -1;38034 -1;32341 -1;38455 -1;39123 -2;39201 -2;39892 -1;39953 -1;35463 -1;40346 -1;40390 -2;40445 -2;40489 -1;40535 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09091 B10944.156;21927 B10944.206;22916 B10944.161;26597 B10944.192;27052 B10944.162;26597 B10944.207;27052 B10944.163;30975 B10944.193;31150 B10944.164;25310 B10944.208;30456 B10944.169;35146 B10944.196;36863 B10944.170;35146 B10944.209;36863 B10944.171;38010 B10944.197;38034 B10944.172;32341 B10944.210;38455 B10944.177;39123 B10944.200;39201 B10944.178;39123 B10944.211;39201 B10944.179;39892 B10944.201;39953 B10944.180;35463 B10944.212;40346 B10944.185;40390 B10944.204;40445 B10944.186;40390 B10944.213;40445 B10944.187;40489 B10944.205;40535 B10944.188"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09088 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-91471) 4194304, degreeTerms% "09088 1;09090 -1;21947 -1;22924 -1;26607 -2;27063 -2;30983 -1;31159 -1;25310 -1;30456 -1;35146 -2;36863 -2;38010 -1;38034 -1;32367 -1;38463 -1;39134 -2;39212 -2;39901 -1;39962 -1;35463 -1;40346 -1;40390 -2;40445 -2;40489 -1;40535 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09090 B10944.156;21947 B10944.214;22924 B10944.165;26607 B10944.194;27063 B10944.166;26607 B10944.215;27063 B10944.167;30983 B10944.195;31159 B10944.168;25310 B10944.208;30456 B10944.169;35146 B10944.196;36863 B10944.170;35146 B10944.209;36863 B10944.171;38010 B10944.197;38034 B10944.172;32367 B10944.216;38463 B10944.181;39134 B10944.202;39212 B10944.182;39134 B10944.217;39212 B10944.183;39901 B10944.203;39962 B10944.184;35463 B10944.212;40346 B10944.185;40390 B10944.204;40445 B10944.186;40390 B10944.213;40445 B10944.187;40489 B10944.205;40535 B10944.188"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09088 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-73599) 67108864, degreeTerms% "09088 1;09089 -1;30413 -1;34784 -1;34952 -2;35265 -2;35887 -1;36011 -1;32341 -1;38455 -1;39123 -2;39201 -2;39892 -1;39953 -1;32367 -1;38463 -1;39134 -2;39212 -2;39901 -1;39962 -1;35463 -1;40346 -1;40390 -2;40445 -2;40489 -1;40535 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09089 B10944.156;30413 B10944.218;34784 B10944.173;34952 B10944.198;35265 B10944.174;34952 B10944.219;35265 B10944.175;35887 B10944.199;36011 B10944.176;32341 B10944.210;38455 B10944.177;39123 B10944.200;39201 B10944.178;39123 B10944.211;39201 B10944.179;39892 B10944.201;39953 B10944.180;32367 B10944.216;38463 B10944.181;39134 B10944.202;39212 B10944.182;39134 B10944.217;39212 B10944.183;39901 B10944.203;39962 B10944.184;35463 B10944.212;40346 B10944.185;40390 B10944.204;40445 B10944.186;40390 B10944.213;40445 B10944.187;40489 B10944.205;40535 B10944.188"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03235 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-472553) 33554432, degreeTerms% "03235 1;03236 -1;09098 -1;11207 -2;11830 -1;12853 -2;14762 -4;15501 -2;14510 -1;15211 -2;15684 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03236 B10944.124;09098 B10944.125;12853 B10944.126;12853 B10944.127;14510 B10944.128;11207 B10944.129;14762 B10944.130;14762 B10944.131;15211 B10944.132;11207 B10944.133;14762 B10944.134;14762 B10944.135;15211 B10944.136;11830 B10944.137;15501 B10944.138;15501 B10944.139;15684 B10944.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03235 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-195653) 33554432, degreeTerms% "03235 1;03238 -1;08474 -1;11207 -1;11074 -1;11830 -1;10574 -2;14762 -2;13947 -2;15501 -2;11584 -1;15211 -1;14380 -1;15684 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03238 B10944.141;08474 B10944.142;10574 B10944.143;10574 B10944.144;11584 B10944.145;11074 B10944.146;13947 B10944.147;13947 B10944.148;14380 B10944.149;11207 B10944.129;14762 B10944.130;14762 B10944.131;15211 B10944.132;11830 B10944.137;15501 B10944.138;15501 B10944.139;15684 B10944.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-195653) 33554432, degreeTerms% "03235 1;03238 -1;08474 -1;11207 -1;11074 -1;11830 -1;10574 -2;14762 -2;13947 -2;15501 -2;11584 -1;15211 -1;14380 -1;15684 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03235 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1028043) 33554432, degreeTerms% "03235 1;03242 -1;06731 -1;12853 -1;10574 -2;14762 -2;13947 -1;15501 -1;08120 -1;14510 -1;11584 -2;15211 -2;14380 -1;15684 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03242 B10944.220;06731 B10944.150;08120 B10944.151;10574 B10944.143;11584 B10944.145;10574 B10944.152;11584 B10944.153;13947 B10944.147;14380 B10944.149;12853 B10944.126;14510 B10944.128;14762 B10944.130;15211 B10944.132;14762 B10944.134;15211 B10944.136;15501 B10944.138;15684 B10944.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1028043) 33554432, degreeTerms% "03235 1;03242 -1;06731 -1;12853 -1;10574 -2;14762 -2;13947 -1;15501 -1;08120 -1;14510 -1;11584 -2;15211 -2;14380 -1;15684 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09094 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-91557) 16777216, degreeTerms% "09094 1;09098 -1;17852 -1;19727 -2;21027 -1;22917 -2;27053 -4;31152 -2;30457 -1;36864 -2;38035 -1;34785 -1;35266 -2;36012 -1;38456 -2;39202 -4;39954 -2;40347 -1;40446 -2;40536 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09098 B10944.156;17852 B10944.157;19727 B10944.158;19727 B10944.159;21027 B10944.160;22917 B10944.161;27053 B10944.162;27053 B10944.163;31152 B10944.164;22917 B10944.165;27053 B10944.166;27053 B10944.167;31152 B10944.168;30457 B10944.169;36864 B10944.170;36864 B10944.171;38035 B10944.172;34785 B10944.173;35266 B10944.174;35266 B10944.175;36012 B10944.176;38456 B10944.177;39202 B10944.178;39202 B10944.179;39954 B10944.180;38456 B10944.181;39202 B10944.182;39202 B10944.183;39954 B10944.184;40347 B10944.185;40446 B10944.186;40446 B10944.187;40536 B10944.188"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09094 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1087905) 67108864, degreeTerms% "09094 1;09097 -1;18878 -1;19727 -1;20932 -1;21027 -1;26598 -2;27053 -2;30976 -2;31152 -2;35148 -1;36864 -1;38011 -1;38035 -1;34953 -1;35266 -1;35888 -1;36012 -1;39124 -2;39202 -2;39893 -2;39954 -2;40391 -1;40446 -1;40490 -1;40536 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09097 B10944.189;18878 B10944.190;19727 B10944.158;20932 B10944.191;21027 B10944.160;26598 B10944.192;27053 B10944.162;30976 B10944.193;31152 B10944.164;26598 B10944.194;27053 B10944.166;30976 B10944.195;31152 B10944.168;35148 B10944.196;36864 B10944.170;38011 B10944.197;38035 B10944.172;34953 B10944.198;35266 B10944.174;35888 B10944.199;36012 B10944.176;39124 B10944.200;39202 B10944.178;39893 B10944.201;39954 B10944.180;39124 B10944.202;39202 B10944.182;39893 B10944.203;39954 B10944.184;40391 B10944.204;40446 B10944.186;40490 B10944.205;40536 B10944.188"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1087905) 67108864, degreeTerms% "09094 1;09097 -1;18878 -1;19727 -1;20932 -1;21027 -1;26598 -2;27053 -2;30976 -2;31152 -2;35148 -1;36864 -1;38011 -1;38035 -1;34953 -1;35266 -1;35888 -1;36012 -1;39124 -2;39202 -2;39893 -2;39954 -2;40391 -1;40446 -1;40490 -1;40536 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09094 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-732925) 67108864, degreeTerms% "09094 1;09096 -1;21930 -1;22917 -1;26598 -2;27053 -2;30976 -1;31152 -1;25313 -1;30457 -1;35148 -2;36864 -2;38011 -1;38035 -1;32346 -1;38456 -1;39124 -2;39202 -2;39893 -1;39954 -1;35465 -1;40347 -1;40391 -2;40446 -2;40490 -1;40536 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09096 B10944.221;21930 B10944.206;22917 B10944.161;26598 B10944.192;27053 B10944.162;26598 B10944.207;27053 B10944.163;30976 B10944.193;31152 B10944.164;25313 B10944.208;30457 B10944.169;35148 B10944.196;36864 B10944.170;35148 B10944.209;36864 B10944.171;38011 B10944.197;38035 B10944.172;32346 B10944.210;38456 B10944.177;39124 B10944.200;39202 B10944.178;39124 B10944.211;39202 B10944.179;39893 B10944.201;39954 B10944.180;35465 B10944.212;40347 B10944.185;40391 B10944.204;40446 B10944.186;40391 B10944.213;40446 B10944.187;40490 B10944.205;40536 B10944.188"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows11008
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11024

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09094 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-732925) 67108864, degreeTerms% "09094 1;09096 -1;21930 -1;22917 -1;26598 -2;27053 -2;30976 -1;31152 -1;25313 -1;30457 -1;35148 -2;36864 -2;38011 -1;38035 -1;32346 -1;38456 -1;39124 -2;39202 -2;39893 -1;39954 -1;35465 -1;40347 -1;40391 -2;40446 -2;40490 -1;40536 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09096 B10944.221;21930 B10944.206;22917 B10944.161;26598 B10944.192;27053 B10944.162;26598 B10944.207;27053 B10944.163;30976 B10944.193;31152 B10944.164;25313 B10944.208;30457 B10944.169;35148 B10944.196;36864 B10944.170;35148 B10944.209;36864 B10944.171;38011 B10944.197;38035 B10944.172;32346 B10944.210;38456 B10944.177;39124 B10944.200;39202 B10944.178;39124 B10944.211;39202 B10944.179;39893 B10944.201;39954 B10944.180;35465 B10944.212;40347 B10944.185;40391 B10944.204;40446 B10944.186;40391 B10944.213;40446 B10944.187;40490 B10944.205;40536 B10944.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09094 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1084199) 67108864, degreeTerms% "09094 1;09095 -1;30414 -1;34785 -1;34953 -2;35266 -2;35888 -1;36012 -1;32346 -2;38456 -2;39124 -4;39202 -4;39893 -2;39954 -2;35465 -1;40347 -1;40391 -2;40446 -2;40490 -1;40536 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09095 B10944.156;30414 B10944.218;34785 B10944.173;34953 B10944.198;35266 B10944.174;34953 B10944.219;35266 B10944.175;35888 B10944.199;36012 B10944.176;32346 B10944.210;38456 B10944.177;39124 B10944.200;39202 B10944.178;39124 B10944.211;39202 B10944.179;39893 B10944.201;39954 B10944.180;32346 B10944.216;38456 B10944.181;39124 B10944.202;39202 B10944.182;39124 B10944.217;39202 B10944.183;39893 B10944.203;39954 B10944.184;35465 B10944.212;40347 B10944.185;40391 B10944.204;40446 B10944.186;40391 B10944.213;40446 B10944.187;40490 B10944.205;40536 B10944.188"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09099 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-238251) 16777216, degreeTerms% "09099 1;09104 -1;17853 -1;19729 -2;21028 -1;22919 -1;27055 -2;31153 -1;22926 -1;27065 -2;31160 -1;30459 -1;36866 -2;38036 -1;34780 -1;35259 -2;36006 -1;38457 -1;39203 -2;39955 -1;38464 -1;39213 -2;39963 -1;40348 -1;40447 -2;40537 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09104 B10944.156;17853 B10944.157;19729 B10944.158;19729 B10944.159;21028 B10944.160;22919 B10944.161;27055 B10944.162;27055 B10944.163;31153 B10944.164;22926 B10944.165;27065 B10944.166;27065 B10944.167;31160 B10944.168;30459 B10944.169;36866 B10944.170;36866 B10944.171;38036 B10944.172;34780 B10944.173;35259 B10944.174;35259 B10944.175;36006 B10944.176;38457 B10944.177;39203 B10944.178;39203 B10944.179;39955 B10944.180;38464 B10944.181;39213 B10944.182;39213 B10944.183;39963 B10944.184;40348 B10944.185;40447 B10944.186;40447 B10944.187;40537 B10944.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09099 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1214299) 67108864, degreeTerms% "09099 1;09103 -1;18879 -1;19729 -1;20933 -1;21028 -1;26599 -1;27055 -1;30977 -1;31153 -1;26608 -1;27065 -1;30984 -1;31160 -1;35151 -1;36866 -1;38012 -1;38036 -1;34949 -1;35259 -1;35882 -1;36006 -1;39125 -1;39203 -1;39894 -1;39955 -1;39135 -1;39213 -1;39902 -1;39963 -1;40392 -1;40447 -1;40491 -1;40537 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09103 B10944.189;18879 B10944.190;19729 B10944.158;20933 B10944.191;21028 B10944.160;26599 B10944.192;27055 B10944.162;30977 B10944.193;31153 B10944.164;26608 B10944.194;27065 B10944.166;30984 B10944.195;31160 B10944.168;35151 B10944.196;36866 B10944.170;38012 B10944.197;38036 B10944.172;34949 B10944.198;35259 B10944.174;35882 B10944.199;36006 B10944.176;39125 B10944.200;39203 B10944.178;39894 B10944.201;39955 B10944.180;39135 B10944.202;39213 B10944.182;39902 B10944.203;39963 B10944.184;40392 B10944.204;40447 B10944.186;40491 B10944.205;40537 B10944.188"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1214299) 67108864, degreeTerms% "09099 1;09103 -1;18879 -1;19729 -1;20933 -1;21028 -1;26599 -1;27055 -1;30977 -1;31153 -1;26608 -1;27065 -1;30984 -1;31160 -1;35151 -1;36866 -1;38012 -1;38036 -1;34949 -1;35259 -1;35882 -1;36006 -1;39125 -1;39203 -1;39894 -1;39955 -1;39135 -1;39213 -1;39902 -1;39963 -1;40392 -1;40447 -1;40491 -1;40537 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09099 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1063211) 16777216, degreeTerms% "09099 1;09102 -1;21931 -1;22919 -1;26599 -2;27055 -2;30977 -1;31153 -1;25316 -1;30459 -1;35151 -2;36866 -2;38012 -1;38036 -1;32343 -1;38457 -1;39125 -2;39203 -2;39894 -1;39955 -1;35467 -1;40348 -1;40392 -2;40447 -2;40491 -1;40537 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09102 B10944.156;21931 B10944.206;22919 B10944.161;26599 B10944.192;27055 B10944.162;26599 B10944.207;27055 B10944.163;30977 B10944.193;31153 B10944.164;25316 B10944.208;30459 B10944.169;35151 B10944.196;36866 B10944.170;35151 B10944.209;36866 B10944.171;38012 B10944.197;38036 B10944.172;32343 B10944.210;38457 B10944.177;39125 B10944.200;39203 B10944.178;39125 B10944.211;39203 B10944.179;39894 B10944.201;39955 B10944.180;35467 B10944.212;40348 B10944.185;40392 B10944.204;40447 B10944.186;40392 B10944.213;40447 B10944.187;40491 B10944.205;40537 B10944.188"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09099 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-670805) 33554432, degreeTerms% "09099 1;09101 -1;21948 -1;22926 -1;26608 -2;27065 -2;30984 -1;31160 -1;25316 -1;30459 -1;35151 -2;36866 -2;38012 -1;38036 -1;32357 -1;38464 -1;39135 -2;39213 -2;39902 -1;39963 -1;35467 -1;40348 -1;40392 -2;40447 -2;40491 -1;40537 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09101 B10944.156;21948 B10944.214;22926 B10944.165;26608 B10944.194;27065 B10944.166;26608 B10944.215;27065 B10944.167;30984 B10944.195;31160 B10944.168;25316 B10944.208;30459 B10944.169;35151 B10944.196;36866 B10944.170;35151 B10944.209;36866 B10944.171;38012 B10944.197;38036 B10944.172;32357 B10944.216;38464 B10944.181;39135 B10944.202;39213 B10944.182;39135 B10944.217;39213 B10944.183;39902 B10944.203;39963 B10944.184;35467 B10944.212;40348 B10944.185;40392 B10944.204;40447 B10944.186;40392 B10944.213;40447 B10944.187;40491 B10944.205;40537 B10944.188"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09099 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-16189) 524288, degreeTerms% "09099 1;09100 -1;30400 -1;34780 -1;34949 -2;35259 -2;35882 -1;36006 -1;32343 -1;38457 -1;39125 -2;39203 -2;39894 -1;39955 -1;32357 -1;38464 -1;39135 -2;39213 -2;39902 -1;39963 -1;35467 -1;40348 -1;40392 -2;40447 -2;40491 -1;40537 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09100 B10944.156;30400 B10944.218;34780 B10944.173;34949 B10944.198;35259 B10944.174;34949 B10944.219;35259 B10944.175;35882 B10944.199;36006 B10944.176;32343 B10944.210;38457 B10944.177;39125 B10944.200;39203 B10944.178;39125 B10944.211;39203 B10944.179;39894 B10944.201;39955 B10944.180;32357 B10944.216;38464 B10944.181;39135 B10944.202;39213 B10944.182;39135 B10944.217;39213 B10944.183;39902 B10944.203;39963 B10944.184;35467 B10944.212;40348 B10944.185;40392 B10944.204;40447 B10944.186;40392 B10944.213;40447 B10944.187;40491 B10944.205;40537 B10944.188"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03247 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1520953) 67108864, degreeTerms% "03247 1;03248 -1;09110 -1;11100 -2;11785 -1;12872 -1;14755 -2;15444 -1;12983 -1;14809 -2;15449 -1;14529 -1;15228 -2;15689 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03248 B10944.124;09110 B10944.125;12872 B10944.126;12983 B10944.127;14529 B10944.128;11100 B10944.129;14755 B10944.130;14809 B10944.222;15228 B10944.132;11100 B10944.133;14755 B10944.134;14809 B10944.223;15228 B10944.136;11785 B10944.137;15444 B10944.224;15449 B10944.225;15689 B10944.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03247 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-581) 8388608, degreeTerms% "03247 1;03250 -1;08413 -1;11100 -1;10993 -1;11785 -1;10553 -1;14755 -1;13953 -1;15444 -1;10679 -1;14809 -1;14013 -1;15449 -1;11589 -1;15228 -1;14384 -1;15689 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03250 B10944.141;08413 B10944.142;10553 B10944.143;10679 B10944.144;11589 B10944.145;10993 B10944.146;13953 B10944.147;14013 B10944.148;14384 B10944.149;11100 B10944.129;14755 B10944.130;14809 B10944.222;15228 B10944.132;11785 B10944.137;15444 B10944.224;15449 B10944.225;15689 B10944.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-581) 8388608, degreeTerms% "03247 1;03250 -1;08413 -1;11100 -1;10993 -1;11785 -1;10553 -1;14755 -1;13953 -1;15444 -1;10679 -1;14809 -1;14013 -1;15449 -1;11589 -1;15228 -1;14384 -1;15689 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03247 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2707189) 67108864, degreeTerms% "03247 1;03258 -1;06737 -1;12872 -1;10553 -2;14755 -2;13953 -1;15444 -1;08129 -1;14529 -1;11589 -2;15228 -2;14384 -1;15689 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03258 B10944.124;06737 B10944.150;08129 B10944.151;10553 B10944.143;11589 B10944.145;10553 B10944.152;11589 B10944.153;13953 B10944.147;14384 B10944.149;12872 B10944.126;14529 B10944.128;14755 B10944.130;15228 B10944.132;14755 B10944.134;15228 B10944.136;15444 B10944.224;15689 B10944.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03247 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-709749) 33554432, degreeTerms% "03247 1;03254 -1;06801 -1;12983 -1;10679 -2;14809 -2;14013 -1;15449 -1;08129 -1;14529 -1;11589 -2;15228 -2;14384 -1;15689 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03254 B10944.124;06801 B10944.154;08129 B10944.151;10679 B10944.144;11589 B10944.145;10679 B10944.155;11589 B10944.153;14013 B10944.148;14384 B10944.149;12983 B10944.127;14529 B10944.128;14809 B10944.222;15228 B10944.132;14809 B10944.223;15228 B10944.136;15449 B10944.225;15689 B10944.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09105 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-68859) 8388608, degreeTerms% "09105 1;09110 -1;17854 -1;19730 -2;21029 -1;22922 -1;27057 -2;31154 -1;22929 -1;27067 -2;31161 -1;30464 -1;36870 -2;38040 -1;34786 -1;35267 -2;36013 -1;38460 -1;39207 -2;39959 -1;38467 -1;39217 -2;39967 -1;40352 -1;40448 -2;40538 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09110 B10944.156;17854 B10944.157;19730 B10944.158;19730 B10944.159;21029 B10944.160;22922 B10944.161;27057 B10944.162;27057 B10944.163;31154 B10944.164;22929 B10944.165;27067 B10944.166;27067 B10944.167;31161 B10944.168;30464 B10944.169;36870 B10944.170;36870 B10944.171;38040 B10944.172;34786 B10944.173;35267 B10944.174;35267 B10944.175;36013 B10944.176;38460 B10944.177;39207 B10944.178;39207 B10944.179;39959 B10944.180;38467 B10944.181;39217 B10944.182;39217 B10944.183;39967 B10944.184;40352 B10944.185;40448 B10944.186;40448 B10944.187;40538 B10944.188"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09105 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-724165) 67108864, degreeTerms% "09105 1;09109 -1;18862 -1;19730 -1;20934 -1;21029 -1;26601 -1;27057 -1;30978 -1;31154 -1;26610 -1;27067 -1;30985 -1;31161 -1;35150 -1;36870 -1;38013 -1;38040 -1;34931 -1;35267 -1;35889 -1;36013 -1;39129 -1;39207 -1;39898 -1;39959 -1;39139 -1;39217 -1;39906 -1;39967 -1;40393 -1;40448 -1;40492 -1;40538 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09109 B10944.189;18862 B10944.190;19730 B10944.158;20934 B10944.191;21029 B10944.160;26601 B10944.192;27057 B10944.162;30978 B10944.193;31154 B10944.164;26610 B10944.194;27067 B10944.166;30985 B10944.195;31161 B10944.168;35150 B10944.196;36870 B10944.170;38013 B10944.197;38040 B10944.172;34931 B10944.198;35267 B10944.174;35889 B10944.199;36013 B10944.176;39129 B10944.200;39207 B10944.178;39898 B10944.201;39959 B10944.180;39139 B10944.202;39217 B10944.182;39906 B10944.203;39967 B10944.184;40393 B10944.204;40448 B10944.186;40492 B10944.205;40538 B10944.188"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-724165) 67108864, degreeTerms% "09105 1;09109 -1;18862 -1;19730 -1;20934 -1;21029 -1;26601 -1;27057 -1;30978 -1;31154 -1;26610 -1;27067 -1;30985 -1;31161 -1;35150 -1;36870 -1;38013 -1;38040 -1;34931 -1;35267 -1;35889 -1;36013 -1;39129 -1;39207 -1;39898 -1;39959 -1;39139 -1;39217 -1;39906 -1;39967 -1;40393 -1;40448 -1;40492 -1;40538 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows11024
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11040

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09105 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1564115) 67108864, degreeTerms% "09105 1;09108 -1;21933 -1;22922 -1;26601 -2;27057 -2;30978 -1;31154 -1;25317 -1;30464 -1;35150 -2;36870 -2;38013 -1;38040 -1;32347 -1;38460 -1;39129 -2;39207 -2;39898 -1;39959 -1;35469 -1;40352 -1;40393 -2;40448 -2;40492 -1;40538 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09108 B10944.156;21933 B10944.206;22922 B10944.161;26601 B10944.192;27057 B10944.162;26601 B10944.207;27057 B10944.163;30978 B10944.193;31154 B10944.164;25317 B10944.208;30464 B10944.169;35150 B10944.196;36870 B10944.170;35150 B10944.209;36870 B10944.171;38013 B10944.197;38040 B10944.172;32347 B10944.210;38460 B10944.177;39129 B10944.200;39207 B10944.178;39129 B10944.211;39207 B10944.179;39898 B10944.201;39959 B10944.180;35469 B10944.212;40352 B10944.185;40393 B10944.204;40448 B10944.186;40393 B10944.213;40448 B10944.187;40492 B10944.205;40538 B10944.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09105 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-401377) 33554432, degreeTerms% "09105 1;09107 -1;21950 -1;22929 -1;26610 -2;27067 -2;30985 -1;31161 -1;25317 -1;30464 -1;35150 -2;36870 -2;38013 -1;38040 -1;32368 -1;38467 -1;39139 -2;39217 -2;39906 -1;39967 -1;35469 -1;40352 -1;40393 -2;40448 -2;40492 -1;40538 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09107 B10944.156;21950 B10944.214;22929 B10944.165;26610 B10944.194;27067 B10944.166;26610 B10944.215;27067 B10944.167;30985 B10944.195;31161 B10944.168;25317 B10944.208;30464 B10944.169;35150 B10944.196;36870 B10944.170;35150 B10944.209;36870 B10944.171;38013 B10944.197;38040 B10944.172;32368 B10944.216;38467 B10944.181;39139 B10944.202;39217 B10944.182;39139 B10944.217;39217 B10944.183;39906 B10944.203;39967 B10944.184;35469 B10944.212;40352 B10944.185;40393 B10944.204;40448 B10944.186;40393 B10944.213;40448 B10944.187;40492 B10944.205;40538 B10944.188"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09105 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3832675) 67108864, degreeTerms% "09105 1;09106 -1;30415 -1;34786 -1;34931 -2;35267 -2;35889 -1;36013 -1;32347 -1;38460 -1;39129 -2;39207 -2;39898 -1;39959 -1;32368 -1;38467 -1;39139 -2;39217 -2;39906 -1;39967 -1;35469 -1;40352 -1;40393 -2;40448 -2;40492 -1;40538 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09106 B10944.156;30415 B10944.218;34786 B10944.173;34931 B10944.198;35267 B10944.174;34931 B10944.219;35267 B10944.175;35889 B10944.199;36013 B10944.176;32347 B10944.210;38460 B10944.177;39129 B10944.200;39207 B10944.178;39129 B10944.211;39207 B10944.179;39898 B10944.201;39959 B10944.180;32368 B10944.216;38467 B10944.181;39139 B10944.202;39217 B10944.182;39139 B10944.217;39217 B10944.183;39906 B10944.203;39967 B10944.184;35469 B10944.212;40352 B10944.185;40393 B10944.204;40448 B10944.186;40393 B10944.213;40448 B10944.187;40492 B10944.205;40538 B10944.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03127 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1715357) 33554432, degreeTerms% "03127 1;03128 -1;09117 -1;11140 -1;11221 -1;11812 -1;12841 -1;14691 -1;14737 -1;15465 -1;12977 -1;14763 -1;14865 -1;15503 -1;14499 -1;15140 -1;15205 -1;15646 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03128 B10944.124;09117 B10944.125;12841 B10944.126;12977 B10944.127;14499 B10944.226;11140 B10944.129;14691 B10944.130;14763 B10944.222;15140 B10944.132;11221 B10944.133;14737 B10944.134;14865 B10944.135;15205 B10944.227;11812 B10944.137;15465 B10944.138;15503 B10944.225;15646 B10944.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03127 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-951253) 16777216, degreeTerms% "03127 1;03133 -1;08373 -1;11140 -1;11037 -1;11812 -1;10427 -1;14691 -1;13847 -1;15465 -1;10651 -1;14763 -1;13979 -1;15503 -1;11495 -1;15140 -1;14340 -1;15646 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03133 B10944.124;08373 B10944.142;10427 B10944.143;10651 B10944.144;11495 B10944.145;11037 B10944.146;13847 B10944.147;13979 B10944.148;14340 B10944.149;11140 B10944.129;14691 B10944.130;14763 B10944.222;15140 B10944.132;11812 B10944.137;15465 B10944.138;15503 B10944.225;15646 B10944.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03127 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-998597) 33554432, degreeTerms% "03127 1;03130 -1;08447 -1;11221 -1;11037 -1;11812 -1;10483 -1;14737 -1;13847 -1;15465 -1;10714 -1;14865 -1;13979 -1;15503 -1;11539 -1;15205 -1;14340 -1;15646 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03130 B10944.124;08447 B10944.228;10483 B10944.152;10714 B10944.155;11539 B10944.153;11037 B10944.146;13847 B10944.147;13979 B10944.148;14340 B10944.149;11221 B10944.133;14737 B10944.134;14865 B10944.135;15205 B10944.227;11812 B10944.137;15465 B10944.138;15503 B10944.225;15646 B10944.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03127 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-668725) 67108864, degreeTerms% "03127 1;03142 -1;06670 -1;12841 -1;10427 -1;14691 -1;10483 -1;14737 -1;13847 -1;15465 -1;08080 -1;14499 -1;11495 -1;15140 -1;11539 -1;15205 -1;14340 -1;15646 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03142 B10944.124;06670 B10944.150;08080 B10944.151;10427 B10944.143;11495 B10944.145;10483 B10944.152;11539 B10944.153;13847 B10944.147;14340 B10944.149;12841 B10944.126;14499 B10944.226;14691 B10944.130;15140 B10944.132;14737 B10944.134;15205 B10944.227;15465 B10944.138;15646 B10944.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03127 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2872311) 67108864, degreeTerms% "03127 1;03137 -1;06781 -1;12977 -1;10651 -1;14763 -1;10714 -1;14865 -1;13979 -1;15503 -1;08080 -1;14499 -1;11495 -1;15140 -1;11539 -1;15205 -1;14340 -1;15646 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03137 B10944.124;06781 B10944.154;08080 B10944.151;10651 B10944.144;11495 B10944.145;10714 B10944.155;11539 B10944.153;13979 B10944.148;14340 B10944.149;12977 B10944.127;14499 B10944.226;14763 B10944.222;15140 B10944.132;14865 B10944.135;15205 B10944.227;15503 B10944.225;15646 B10944.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09111 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1114977) 33554432, degreeTerms% "09111 1;09117 -1;17855 -1;19731 -1;19734 -1;21030 -1;22920 -1;27056 -1;27060 -1;31155 -1;22930 -1;27068 -1;27072 -1;31163 -1;30460 -1;36867 -1;36872 -1;38041 -1;34787 -1;35269 -1;35271 -1;36015 -1;38461 -1;39208 -1;39210 -1;39960 -1;38469 -1;39219 -1;39221 -1;39969 -1;40353 -1;40449 -1;40451 -1;40539 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09117 B10944.156;17855 B10944.157;19731 B10944.158;19734 B10944.159;21030 B10944.160;22920 B10944.161;27056 B10944.162;27060 B10944.163;31155 B10944.164;22930 B10944.165;27068 B10944.166;27072 B10944.167;31163 B10944.168;30460 B10944.169;36867 B10944.170;36872 B10944.171;38041 B10944.172;34787 B10944.173;35269 B10944.174;35271 B10944.175;36015 B10944.176;38461 B10944.177;39208 B10944.178;39210 B10944.179;39960 B10944.180;38469 B10944.181;39219 B10944.182;39221 B10944.183;39969 B10944.184;40353 B10944.185;40449 B10944.186;40451 B10944.187;40539 B10944.188"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09111 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-823149) 16777216, degreeTerms% "09111 1;09116 -1;18868 -1;19731 -1;20935 -1;21030 -1;26600 -1;27056 -1;30979 -1;31155 -1;26611 -1;27068 -1;30988 -1;31163 -1;35139 -1;36867 -1;38014 -1;38041 -1;34943 -1;35269 -1;35891 -1;36015 -1;39130 -1;39208 -1;39899 -1;39960 -1;39141 -1;39219 -1;39908 -1;39969 -1;40394 -1;40449 -1;40493 -1;40539 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09116 B10944.156;18868 B10944.190;19731 B10944.158;20935 B10944.191;21030 B10944.160;26600 B10944.192;27056 B10944.162;30979 B10944.193;31155 B10944.164;26611 B10944.194;27068 B10944.166;30988 B10944.195;31163 B10944.168;35139 B10944.196;36867 B10944.170;38014 B10944.197;38041 B10944.172;34943 B10944.198;35269 B10944.174;35891 B10944.199;36015 B10944.176;39130 B10944.200;39208 B10944.178;39899 B10944.201;39960 B10944.180;39141 B10944.202;39219 B10944.182;39908 B10944.203;39969 B10944.184;40394 B10944.204;40449 B10944.186;40493 B10944.205;40539 B10944.188"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09111 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1998931) 67108864, degreeTerms% "09111 1;09115 -1;18880 -1;19734 -1;20935 -1;21030 -1;26604 -1;27060 -1;30979 -1;31155 -1;26615 -1;27072 -1;30988 -1;31163 -1;35147 -1;36872 -1;38014 -1;38041 -1;34954 -1;35271 -1;35891 -1;36015 -1;39132 -1;39210 -1;39899 -1;39960 -1;39143 -1;39221 -1;39908 -1;39969 -1;40396 -1;40451 -1;40493 -1;40539 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09115 B10944.156;18880 B10944.229;19734 B10944.159;20935 B10944.191;21030 B10944.160;26604 B10944.207;27060 B10944.163;30979 B10944.193;31155 B10944.164;26615 B10944.215;27072 B10944.167;30988 B10944.195;31163 B10944.168;35147 B10944.209;36872 B10944.171;38014 B10944.197;38041 B10944.172;34954 B10944.219;35271 B10944.175;35891 B10944.199;36015 B10944.176;39132 B10944.211;39210 B10944.179;39899 B10944.201;39960 B10944.180;39143 B10944.217;39221 B10944.183;39908 B10944.203;39969 B10944.184;40396 B10944.213;40451 B10944.187;40493 B10944.205;40539 B10944.188"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09111 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1618255) 33554432, degreeTerms% "09111 1;09114 -1;21928 -1;22920 -1;26600 -1;27056 -1;26604 -1;27060 -1;30979 -1;31155 -1;25311 -1;30460 -1;35139 -1;36867 -1;35147 -1;36872 -1;38014 -1;38041 -1;32333 -1;38461 -1;39130 -1;39208 -1;39132 -1;39210 -1;39899 -1;39960 -1;35457 -1;40353 -1;40394 -1;40449 -1;40396 -1;40451 -1;40493 -1;40539 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09114 B10944.156;21928 B10944.206;22920 B10944.161;26600 B10944.192;27056 B10944.162;26604 B10944.207;27060 B10944.163;30979 B10944.193;31155 B10944.164;25311 B10944.208;30460 B10944.169;35139 B10944.196;36867 B10944.170;35147 B10944.209;36872 B10944.171;38014 B10944.197;38041 B10944.172;32333 B10944.210;38461 B10944.177;39130 B10944.200;39208 B10944.178;39132 B10944.211;39210 B10944.179;39899 B10944.201;39960 B10944.180;35457 B10944.212;40353 B10944.185;40394 B10944.204;40449 B10944.186;40396 B10944.213;40451 B10944.187;40493 B10944.205;40539 B10944.188"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09111 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1294693) 33554432, degreeTerms% "09111 1;09113 -1;21949 -1;22930 -1;26611 -1;27068 -1;26615 -1;27072 -1;30988 -1;31163 -1;25311 -1;30460 -1;35139 -1;36867 -1;35147 -1;36872 -1;38014 -1;38041 -1;32365 -1;38469 -1;39141 -1;39219 -1;39143 -1;39221 -1;39908 -1;39969 -1;35457 -1;40353 -1;40394 -1;40449 -1;40396 -1;40451 -1;40493 -1;40539 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09113 B10944.156;21949 B10944.214;22930 B10944.165;26611 B10944.194;27068 B10944.166;26615 B10944.215;27072 B10944.167;30988 B10944.195;31163 B10944.168;25311 B10944.208;30460 B10944.169;35139 B10944.196;36867 B10944.170;35147 B10944.209;36872 B10944.171;38014 B10944.197;38041 B10944.172;32365 B10944.216;38469 B10944.181;39141 B10944.202;39219 B10944.182;39143 B10944.217;39221 B10944.183;39908 B10944.203;39969 B10944.184;35457 B10944.212;40353 B10944.185;40394 B10944.204;40449 B10944.186;40396 B10944.213;40451 B10944.187;40493 B10944.205;40539 B10944.188"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09111 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1719941) 67108864, degreeTerms% "09111 1;09112 -1;30408 -1;34787 -1;34943 -1;35269 -1;34954 -1;35271 -1;35891 -1;36015 -1;32333 -1;38461 -1;39130 -1;39208 -1;39132 -1;39210 -1;39899 -1;39960 -1;32365 -1;38469 -1;39141 -1;39219 -1;39143 -1;39221 -1;39908 -1;39969 -1;35457 -1;40353 -1;40394 -1;40449 -1;40396 -1;40451 -1;40493 -1;40539 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09112 B10944.156;30408 B10944.218;34787 B10944.173;34943 B10944.198;35269 B10944.174;34954 B10944.219;35271 B10944.175;35891 B10944.199;36015 B10944.176;32333 B10944.210;38461 B10944.177;39130 B10944.200;39208 B10944.178;39132 B10944.211;39210 B10944.179;39899 B10944.201;39960 B10944.180;32365 B10944.216;38469 B10944.181;39141 B10944.202;39219 B10944.182;39143 B10944.217;39221 B10944.183;39908 B10944.203;39969 B10944.184;35457 B10944.212;40353 B10944.185;40394 B10944.204;40449 B10944.186;40396 B10944.213;40451 B10944.187;40493 B10944.205;40539 B10944.188"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03177 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3690777) 67108864, degreeTerms% "03177 1;03178 -1;09124 -1;11147 -1;11228 -1;11819 -1;12866 -1;14743 -1;14769 -1;15497 -1;12899 -1;14711 -1;14840 -1;15482 -1;14514 -1;15164 -1;15216 -1;15664 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03178 B10944.124;09124 B10944.230;12899 B10944.126;12866 B10944.127;14514 B10944.226;11147 B10944.129;14711 B10944.130;14743 B10944.131;15164 B10944.132;11228 B10944.231;14840 B10944.134;14769 B10944.135;15216 B10944.227;11819 B10944.137;15482 B10944.138;15497 B10944.139;15664 B10944.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03177 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-43675) 1048576, degreeTerms% "03177 1;03183 -1;08387 -1;11147 -1;11044 -1;11819 -1;10546 -1;14743 -1;13940 -1;15497 -1;10469 -1;14711 -1;13868 -1;15482 -1;11513 -1;15164 -1;14356 -1;15664 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03183 B10944.124;08387 B10944.142;10469 B10944.143;10546 B10944.144;11513 B10944.145;11044 B10944.146;13868 B10944.147;13940 B10944.148;14356 B10944.149;11147 B10944.129;14711 B10944.130;14743 B10944.131;15164 B10944.132;11819 B10944.137;15482 B10944.138;15497 B10944.139;15664 B10944.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11040
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11056

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03177 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3278859) 67108864, degreeTerms% "03177 1;03180 -1;08460 -1;11228 -1;11044 -1;11819 -1;10567 -1;14769 -1;13940 -1;15497 -1;10525 -1;14840 -1;13868 -1;15482 -1;11557 -1;15216 -1;14356 -1;15664 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03180 B10944.124;08460 B10944.228;10525 B10944.152;10567 B10944.155;11557 B10944.153;11044 B10944.146;13868 B10944.147;13940 B10944.148;14356 B10944.149;11228 B10944.231;14840 B10944.134;14769 B10944.135;15216 B10944.227;11819 B10944.137;15482 B10944.138;15497 B10944.139;15664 B10944.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03177 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1170229) 16777216, degreeTerms% "03177 1;03187 -1;06724 -1;12866 -1;10546 -1;14743 -1;10567 -1;14769 -1;13940 -1;15497 -1;08096 -1;14514 -1;11513 -1;15164 -1;11557 -1;15216 -1;14356 -1;15664 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03187 B10944.124;06724 B10944.154;08096 B10944.151;10546 B10944.144;11513 B10944.145;10567 B10944.155;11557 B10944.153;13940 B10944.148;14356 B10944.149;12866 B10944.127;14514 B10944.226;14743 B10944.131;15164 B10944.132;14769 B10944.135;15216 B10944.227;15497 B10944.139;15664 B10944.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03177 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1398171) 67108864, degreeTerms% "03177 1;03192 -1;06698 -1;12899 -1;10469 -1;14711 -1;10525 -1;14840 -1;13868 -1;15482 -1;08096 -1;14514 -1;11513 -1;15164 -1;11557 -1;15216 -1;14356 -1;15664 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03192 B10944.124;06698 B10944.150;08096 B10944.151;10469 B10944.143;11513 B10944.145;10525 B10944.152;11557 B10944.153;13868 B10944.147;14356 B10944.149;12899 B10944.126;14514 B10944.226;14711 B10944.130;15164 B10944.132;14840 B10944.134;15216 B10944.227;15482 B10944.138;15664 B10944.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09118 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-880939) 33554432, degreeTerms% "09118 1;09124 -1;17856 -1;19732 -1;19735 -1;21031 -1;22923 -1;27058 -1;27062 -1;31157 -1;22927 -1;27066 -1;27070 -1;31162 -1;30462 -1;36868 -1;36874 -1;38042 -1;34788 -1;35270 -1;35272 -1;36016 -1;38462 -1;39209 -1;39211 -1;39961 -1;38468 -1;39218 -1;39220 -1;39968 -1;40354 -1;40450 -1;40452 -1;40540 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09124 B10944.156;17856 B10944.157;19732 B10944.158;19735 B10944.159;21031 B10944.160;22923 B10944.161;27058 B10944.162;27062 B10944.163;31157 B10944.164;22927 B10944.165;27066 B10944.166;27070 B10944.167;31162 B10944.168;30462 B10944.169;36868 B10944.170;36874 B10944.171;38042 B10944.172;34788 B10944.173;35270 B10944.174;35272 B10944.175;36016 B10944.176;38462 B10944.177;39209 B10944.178;39211 B10944.179;39961 B10944.180;38468 B10944.181;39218 B10944.182;39220 B10944.183;39968 B10944.184;40354 B10944.185;40450 B10944.186;40452 B10944.187;40540 B10944.188"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09118 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5024727) 67108864, degreeTerms% "09118 1;09123 -1;18869 -1;19732 -1;20936 -1;21031 -1;26602 -1;27058 -1;30981 -1;31157 -1;26609 -1;27066 -1;30986 -1;31162 -1;35142 -1;36868 -1;38015 -1;38042 -1;34944 -1;35270 -1;35892 -1;36016 -1;39131 -1;39209 -1;39900 -1;39961 -1;39140 -1;39218 -1;39907 -1;39968 -1;40395 -1;40450 -1;40494 -1;40540 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09123 B10944.156;18869 B10944.232;19732 B10944.158;20936 B10944.191;21031 B10944.160;26602 B10944.192;27058 B10944.162;30981 B10944.193;31157 B10944.164;26609 B10944.194;27066 B10944.166;30986 B10944.195;31162 B10944.168;35142 B10944.233;36868 B10944.170;38015 B10944.197;38042 B10944.172;34944 B10944.234;35270 B10944.174;35892 B10944.199;36016 B10944.176;39131 B10944.200;39209 B10944.178;39900 B10944.201;39961 B10944.180;39140 B10944.202;39218 B10944.182;39907 B10944.203;39968 B10944.184;40395 B10944.204;40450 B10944.186;40494 B10944.205;40540 B10944.188"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09118 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4532333) 67108864, degreeTerms% "09118 1;09122 -1;18881 -1;19735 -1;20936 -1;21031 -1;26606 -1;27062 -1;30981 -1;31157 -1;26613 -1;27070 -1;30986 -1;31162 -1;35149 -1;36874 -1;38015 -1;38042 -1;34955 -1;35272 -1;35892 -1;36016 -1;39133 -1;39211 -1;39900 -1;39961 -1;39142 -1;39220 -1;39907 -1;39968 -1;40397 -1;40452 -1;40494 -1;40540 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09122 B10944.156;18881 B10944.229;19735 B10944.159;20936 B10944.191;21031 B10944.160;26606 B10944.207;27062 B10944.163;30981 B10944.193;31157 B10944.164;26613 B10944.215;27070 B10944.167;30986 B10944.195;31162 B10944.168;35149 B10944.209;36874 B10944.171;38015 B10944.197;38042 B10944.172;34955 B10944.219;35272 B10944.175;35892 B10944.199;36016 B10944.176;39133 B10944.211;39211 B10944.179;39900 B10944.201;39961 B10944.180;39142 B10944.217;39220 B10944.183;39907 B10944.203;39968 B10944.184;40397 B10944.213;40452 B10944.187;40494 B10944.205;40540 B10944.188"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09118 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3940759) 67108864, degreeTerms% "09118 1;09121 -1;21932 -1;22923 -1;26602 -1;27058 -1;26606 -1;27062 -1;30981 -1;31157 -1;25314 -1;30462 -1;35142 -1;36868 -1;35149 -1;36874 -1;38015 -1;38042 -1;32345 -1;38462 -1;39131 -1;39209 -1;39133 -1;39211 -1;39900 -1;39961 -1;35460 -1;40354 -1;40395 -1;40450 -1;40397 -1;40452 -1;40494 -1;40540 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09121 B10944.156;21932 B10944.206;22923 B10944.161;26602 B10944.192;27058 B10944.162;26606 B10944.207;27062 B10944.163;30981 B10944.193;31157 B10944.164;25314 B10944.208;30462 B10944.169;35142 B10944.233;36868 B10944.170;35149 B10944.209;36874 B10944.171;38015 B10944.197;38042 B10944.172;32345 B10944.210;38462 B10944.177;39131 B10944.200;39209 B10944.178;39133 B10944.211;39211 B10944.179;39900 B10944.201;39961 B10944.180;35460 B10944.235;40354 B10944.185;40395 B10944.204;40450 B10944.186;40397 B10944.213;40452 B10944.187;40494 B10944.205;40540 B10944.188"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09118 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-378233) 4194304, degreeTerms% "09118 1;09120 -1;21937 -1;22927 -1;26609 -1;27066 -1;26613 -1;27070 -1;30986 -1;31162 -1;25314 -1;30462 -1;35142 -1;36868 -1;35149 -1;36874 -1;38015 -1;38042 -1;32339 -1;38468 -1;39140 -1;39218 -1;39142 -1;39220 -1;39907 -1;39968 -1;35460 -1;40354 -1;40395 -1;40450 -1;40397 -1;40452 -1;40494 -1;40540 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09120 B10944.156;21937 B10944.214;22927 B10944.165;26609 B10944.194;27066 B10944.166;26613 B10944.215;27070 B10944.167;30986 B10944.195;31162 B10944.168;25314 B10944.208;30462 B10944.169;35142 B10944.233;36868 B10944.170;35149 B10944.209;36874 B10944.171;38015 B10944.197;38042 B10944.172;32339 B10944.216;38468 B10944.181;39140 B10944.202;39218 B10944.182;39142 B10944.217;39220 B10944.183;39907 B10944.203;39968 B10944.184;35460 B10944.235;40354 B10944.185;40395 B10944.204;40450 B10944.186;40397 B10944.213;40452 B10944.187;40494 B10944.205;40540 B10944.188"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09118 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-8827877) 67108864, degreeTerms% "09118 1;09119 -1;30411 -1;34788 -1;34944 -1;35270 -1;34955 -1;35272 -1;35892 -1;36016 -1;32345 -1;38462 -1;39131 -1;39209 -1;39133 -1;39211 -1;39900 -1;39961 -1;32339 -1;38468 -1;39140 -1;39218 -1;39142 -1;39220 -1;39907 -1;39968 -1;35460 -1;40354 -1;40395 -1;40450 -1;40397 -1;40452 -1;40494 -1;40540 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09119 B10944.156;30411 B10944.236;34788 B10944.173;34944 B10944.234;35270 B10944.174;34955 B10944.219;35272 B10944.175;35892 B10944.199;36016 B10944.176;32345 B10944.210;38462 B10944.177;39131 B10944.200;39209 B10944.178;39133 B10944.211;39211 B10944.179;39900 B10944.201;39961 B10944.180;32339 B10944.216;38468 B10944.181;39140 B10944.202;39218 B10944.182;39142 B10944.217;39220 B10944.183;39907 B10944.203;39968 B10944.184;35460 B10944.235;40354 B10944.185;40395 B10944.204;40450 B10944.186;40397 B10944.213;40452 B10944.187;40494 B10944.205;40540 B10944.188"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09125 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1832639) 33554432, degreeTerms% "09125 1;09129 -1;17857 -1;19742 -2;21032 -1;22937 -2;27082 -4;31165 -2;30470 -1;36882 -2;38043 -1;34778 -1;35258 -2;36005 -1;38470 -2;39222 -4;39970 -2;40355 -1;40453 -2;40541 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09129 B10944.156;17857 B10944.157;19742 B10944.158;19742 B10944.159;21032 B10944.160;22937 B10944.161;27082 B10944.162;27082 B10944.163;31165 B10944.164;22937 B10944.165;27082 B10944.166;27082 B10944.167;31165 B10944.168;30470 B10944.169;36882 B10944.170;36882 B10944.171;38043 B10944.172;34778 B10944.173;35258 B10944.174;35258 B10944.175;36005 B10944.176;38470 B10944.177;39222 B10944.178;39222 B10944.179;39970 B10944.180;38470 B10944.181;39222 B10944.182;39222 B10944.183;39970 B10944.184;40355 B10944.185;40453 B10944.186;40453 B10944.187;40541 B10944.188"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09125 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1343793) 33554432, degreeTerms% "09125 1;09128 -1;18882 -1;19742 -1;20938 -1;21032 -1;26616 -2;27082 -2;30990 -2;31165 -2;35162 -1;36882 -1;38016 -1;38043 -1;34948 -1;35258 -1;35881 -1;36005 -1;39144 -2;39222 -2;39909 -2;39970 -2;40398 -1;40453 -1;40495 -1;40541 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09128 B10944.189;18882 B10944.190;19742 B10944.158;20938 B10944.191;21032 B10944.160;26616 B10944.192;27082 B10944.162;30990 B10944.193;31165 B10944.164;26616 B10944.194;27082 B10944.166;30990 B10944.195;31165 B10944.168;35162 B10944.196;36882 B10944.170;38016 B10944.197;38043 B10944.172;34948 B10944.198;35258 B10944.174;35881 B10944.199;36005 B10944.176;39144 B10944.200;39222 B10944.178;39909 B10944.201;39970 B10944.180;39144 B10944.202;39222 B10944.182;39909 B10944.203;39970 B10944.184;40398 B10944.204;40453 B10944.186;40495 B10944.205;40541 B10944.188"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1343793) 33554432, degreeTerms% "09125 1;09128 -1;18882 -1;19742 -1;20938 -1;21032 -1;26616 -2;27082 -2;30990 -2;31165 -2;35162 -1;36882 -1;38016 -1;38043 -1;34948 -1;35258 -1;35881 -1;36005 -1;39144 -2;39222 -2;39909 -2;39970 -2;40398 -1;40453 -1;40495 -1;40541 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09125 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-7042871) 67108864, degreeTerms% "09125 1;09127 -1;21951 -1;22937 -1;26616 -2;27082 -2;30990 -1;31165 -1;25330 -1;30470 -1;35162 -2;36882 -2;38016 -1;38043 -1;32354 -1;38470 -1;39144 -2;39222 -2;39909 -1;39970 -1;35470 -1;40355 -1;40398 -2;40453 -2;40495 -1;40541 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09127 B10944.221;21951 B10944.206;22937 B10944.161;26616 B10944.192;27082 B10944.162;26616 B10944.207;27082 B10944.163;30990 B10944.193;31165 B10944.164;25330 B10944.208;30470 B10944.169;35162 B10944.196;36882 B10944.170;35162 B10944.209;36882 B10944.171;38016 B10944.197;38043 B10944.172;32354 B10944.210;38470 B10944.177;39144 B10944.200;39222 B10944.178;39144 B10944.211;39222 B10944.179;39909 B10944.201;39970 B10944.180;35470 B10944.212;40355 B10944.185;40398 B10944.204;40453 B10944.186;40398 B10944.213;40453 B10944.187;40495 B10944.205;40541 B10944.188"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-7042871) 67108864, degreeTerms% "09125 1;09127 -1;21951 -1;22937 -1;26616 -2;27082 -2;30990 -1;31165 -1;25330 -1;30470 -1;35162 -2;36882 -2;38016 -1;38043 -1;32354 -1;38470 -1;39144 -2;39222 -2;39909 -1;39970 -1;35470 -1;40355 -1;40398 -2;40453 -2;40495 -1;40541 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09125 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-4095173) 67108864, degreeTerms% "09125 1;09126 -1;30397 -1;34778 -1;34948 -2;35258 -2;35881 -1;36005 -1;32354 -2;38470 -2;39144 -4;39222 -4;39909 -2;39970 -2;35470 -1;40355 -1;40398 -2;40453 -2;40495 -1;40541 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09126 B10944.156;30397 B10944.218;34778 B10944.173;34948 B10944.198;35258 B10944.174;34948 B10944.219;35258 B10944.175;35881 B10944.199;36005 B10944.176;32354 B10944.210;38470 B10944.177;39144 B10944.200;39222 B10944.178;39144 B10944.211;39222 B10944.179;39909 B10944.201;39970 B10944.180;32354 B10944.216;38470 B10944.181;39144 B10944.202;39222 B10944.182;39144 B10944.217;39222 B10944.183;39909 B10944.203;39970 B10944.184;35470 B10944.212;40355 B10944.185;40398 B10944.204;40453 B10944.186;40398 B10944.213;40453 B10944.187;40495 B10944.205;40541 B10944.188"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09130 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-374345) 33554432, degreeTerms% "09130 1;09134 -1;17859 -1;19743 -2;21033 -1;22940 -2;27084 -4;31166 -2;30473 -1;36885 -2;38046 -1;34781 -1;35260 -2;36007 -1;38473 -2;39226 -4;39974 -2;40357 -1;40454 -2;40542 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09134 B10944.156;17859 B10944.157;19743 B10944.158;19743 B10944.159;21033 B10944.160;22940 B10944.161;27084 B10944.162;27084 B10944.163;31166 B10944.164;22940 B10944.165;27084 B10944.166;27084 B10944.167;31166 B10944.168;30473 B10944.169;36885 B10944.170;36885 B10944.171;38046 B10944.172;34781 B10944.173;35260 B10944.174;35260 B10944.175;36007 B10944.176;38473 B10944.177;39226 B10944.178;39226 B10944.179;39974 B10944.180;38473 B10944.181;39226 B10944.182;39226 B10944.183;39974 B10944.184;40357 B10944.185;40454 B10944.186;40454 B10944.187;40542 B10944.188"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11056
end
