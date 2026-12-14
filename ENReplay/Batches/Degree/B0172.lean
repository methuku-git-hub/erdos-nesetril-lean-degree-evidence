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
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956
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

/- ENReplay.Batches.Degree.B0172 -/
section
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
end

/- ENReplay.Batches.Degree.B0173 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11072

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09130 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1719747) 67108864, degreeTerms% "09130 1;09133 -1;18863 -1;19743 -1;20939 -1;21033 -1;26618 -2;27084 -2;30991 -2;31166 -2;35161 -1;36885 -1;38017 -1;38046 -1;34930 -1;35260 -1;35883 -1;36007 -1;39148 -2;39226 -2;39913 -2;39974 -2;40399 -1;40454 -1;40496 -1;40542 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09133 B10944.189;18863 B10944.190;19743 B10944.158;20939 B10944.191;21033 B10944.160;26618 B10944.192;27084 B10944.162;30991 B10944.193;31166 B10944.164;26618 B10944.194;27084 B10944.166;30991 B10944.195;31166 B10944.168;35161 B10944.196;36885 B10944.170;38017 B10944.197;38046 B10944.172;34930 B10944.198;35260 B10944.174;35883 B10944.199;36007 B10944.176;39148 B10944.200;39226 B10944.178;39913 B10944.201;39974 B10944.180;39148 B10944.202;39226 B10944.182;39913 B10944.203;39974 B10944.184;40399 B10944.204;40454 B10944.186;40496 B10944.205;40542 B10944.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1719747) 67108864, degreeTerms% "09130 1;09133 -1;18863 -1;19743 -1;20939 -1;21033 -1;26618 -2;27084 -2;30991 -2;31166 -2;35161 -1;36885 -1;38017 -1;38046 -1;34930 -1;35260 -1;35883 -1;36007 -1;39148 -2;39226 -2;39913 -2;39974 -2;40399 -1;40454 -1;40496 -1;40542 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09130 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-91671) 4194304, degreeTerms% "09130 1;09132 -1;21953 -1;22940 -1;26618 -2;27084 -2;30991 -1;31166 -1;25331 -1;30473 -1;35161 -2;36885 -2;38017 -1;38046 -1;32358 -1;38473 -1;39148 -2;39226 -2;39913 -1;39974 -1;35472 -1;40357 -1;40399 -2;40454 -2;40496 -1;40542 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09132 B10944.221;21953 B10944.206;22940 B10944.161;26618 B10944.192;27084 B10944.162;26618 B10944.207;27084 B10944.163;30991 B10944.193;31166 B10944.164;25331 B10944.208;30473 B10944.169;35161 B10944.196;36885 B10944.170;35161 B10944.209;36885 B10944.171;38017 B10944.197;38046 B10944.172;32358 B10944.210;38473 B10944.177;39148 B10944.200;39226 B10944.178;39148 B10944.211;39226 B10944.179;39913 B10944.201;39974 B10944.180;35472 B10944.212;40357 B10944.185;40399 B10944.204;40454 B10944.186;40399 B10944.213;40454 B10944.187;40496 B10944.205;40542 B10944.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-91671) 4194304, degreeTerms% "09130 1;09132 -1;21953 -1;22940 -1;26618 -2;27084 -2;30991 -1;31166 -1;25331 -1;30473 -1;35161 -2;36885 -2;38017 -1;38046 -1;32358 -1;38473 -1;39148 -2;39226 -2;39913 -1;39974 -1;35472 -1;40357 -1;40399 -2;40454 -2;40496 -1;40542 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09130 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1173769) 67108864, degreeTerms% "09130 1;09131 -1;30401 -1;34781 -1;34930 -2;35260 -2;35883 -1;36007 -1;32358 -2;38473 -2;39148 -4;39226 -4;39913 -2;39974 -2;35472 -1;40357 -1;40399 -2;40454 -2;40496 -1;40542 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09131 B10944.156;30401 B10944.218;34781 B10944.173;34930 B10944.198;35260 B10944.174;34930 B10944.219;35260 B10944.175;35883 B10944.199;36007 B10944.176;32358 B10944.210;38473 B10944.177;39148 B10944.200;39226 B10944.178;39148 B10944.211;39226 B10944.179;39913 B10944.201;39974 B10944.180;32358 B10944.216;38473 B10944.181;39148 B10944.202;39226 B10944.182;39148 B10944.217;39226 B10944.183;39913 B10944.203;39974 B10944.184;35472 B10944.212;40357 B10944.185;40399 B10944.204;40454 B10944.186;40399 B10944.213;40454 B10944.187;40496 B10944.205;40542 B10944.188"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09135 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1215761) 67108864, degreeTerms% "09135 1;09141 -1;17860 -1;19744 -1;19746 -1;21034 -1;22938 -1;27083 -1;27087 -1;31167 -1;22941 -1;27085 -1;27089 -1;31168 -1;30471 -1;36883 -1;36887 -1;38047 -1;34782 -1;35262 -1;35263 -1;36009 -1;38474 -1;39227 -1;39229 -1;39975 -1;38475 -1;39228 -1;39230 -1;39976 -1;40358 -1;40455 -1;40456 -1;40543 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09141 B10944.156;17860 B10944.157;19744 B10944.158;19746 B10944.159;21034 B10944.160;22938 B10944.161;27083 B10944.162;27087 B10944.163;31167 B10944.164;22941 B10944.165;27085 B10944.166;27089 B10944.167;31168 B10944.168;30471 B10944.169;36883 B10944.170;36887 B10944.171;38047 B10944.172;34782 B10944.173;35262 B10944.174;35263 B10944.175;36009 B10944.176;38474 B10944.177;39227 B10944.178;39229 B10944.179;39975 B10944.180;38475 B10944.181;39228 B10944.182;39230 B10944.183;39976 B10944.184;40358 B10944.185;40455 B10944.186;40456 B10944.187;40543 B10944.188"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09135 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-8711669) 67108864, degreeTerms% "09135 1;09140 -1;18870 -1;19744 -1;20940 -1;21034 -1;26617 -1;27083 -1;30992 -1;31167 -1;26619 -1;27085 -1;30994 -1;31168 -1;35145 -1;36883 -1;38018 -1;38047 -1;34942 -1;35262 -1;35885 -1;36009 -1;39149 -1;39227 -1;39914 -1;39975 -1;39150 -1;39228 -1;39915 -1;39976 -1;40400 -1;40455 -1;40497 -1;40543 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09140 B10944.156;18870 B10944.190;19744 B10944.158;20940 B10944.191;21034 B10944.160;26617 B10944.192;27083 B10944.162;30992 B10944.193;31167 B10944.164;26619 B10944.194;27085 B10944.166;30994 B10944.195;31168 B10944.168;35145 B10944.196;36883 B10944.170;38018 B10944.197;38047 B10944.172;34942 B10944.198;35262 B10944.174;35885 B10944.199;36009 B10944.176;39149 B10944.200;39227 B10944.178;39914 B10944.201;39975 B10944.180;39150 B10944.202;39228 B10944.182;39915 B10944.203;39976 B10944.184;40400 B10944.204;40455 B10944.186;40497 B10944.205;40543 B10944.188"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09135 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2967651) 33554432, degreeTerms% "09135 1;09139 -1;18883 -1;19746 -1;20940 -1;21034 -1;26621 -1;27087 -1;30992 -1;31167 -1;26623 -1;27089 -1;30994 -1;31168 -1;35158 -1;36887 -1;38018 -1;38047 -1;34950 -1;35263 -1;35885 -1;36009 -1;39151 -1;39229 -1;39914 -1;39975 -1;39152 -1;39230 -1;39915 -1;39976 -1;40401 -1;40456 -1;40497 -1;40543 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09139 B10944.156;18883 B10944.229;19746 B10944.159;20940 B10944.191;21034 B10944.160;26621 B10944.207;27087 B10944.163;30992 B10944.193;31167 B10944.164;26623 B10944.215;27089 B10944.167;30994 B10944.195;31168 B10944.168;35158 B10944.209;36887 B10944.171;38018 B10944.197;38047 B10944.172;34950 B10944.219;35263 B10944.175;35885 B10944.199;36009 B10944.176;39151 B10944.211;39229 B10944.179;39914 B10944.201;39975 B10944.180;39152 B10944.217;39230 B10944.183;39915 B10944.203;39976 B10944.184;40401 B10944.213;40456 B10944.187;40497 B10944.205;40543 B10944.188"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09135 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4398487) 33554432, degreeTerms% "09135 1;09138 -1;21938 -1;22938 -1;26617 -1;27083 -1;26621 -1;27087 -1;30992 -1;31167 -1;25324 -1;30471 -1;35145 -1;36883 -1;35158 -1;36887 -1;38018 -1;38047 -1;32335 -1;38474 -1;39149 -1;39227 -1;39151 -1;39229 -1;39914 -1;39975 -1;35461 -1;40358 -1;40400 -1;40455 -1;40401 -1;40456 -1;40497 -1;40543 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09138 B10944.156;21938 B10944.206;22938 B10944.161;26617 B10944.192;27083 B10944.162;26621 B10944.207;27087 B10944.163;30992 B10944.193;31167 B10944.164;25324 B10944.208;30471 B10944.169;35145 B10944.196;36883 B10944.170;35158 B10944.209;36887 B10944.171;38018 B10944.197;38047 B10944.172;32335 B10944.210;38474 B10944.177;39149 B10944.200;39227 B10944.178;39151 B10944.211;39229 B10944.179;39914 B10944.201;39975 B10944.180;35461 B10944.212;40358 B10944.185;40400 B10944.204;40455 B10944.186;40401 B10944.213;40456 B10944.187;40497 B10944.205;40543 B10944.188"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09135 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3875963) 33554432, degreeTerms% "09135 1;09137 -1;21952 -1;22941 -1;26619 -1;27085 -1;26623 -1;27089 -1;30994 -1;31168 -1;25324 -1;30471 -1;35145 -1;36883 -1;35158 -1;36887 -1;38018 -1;38047 -1;32356 -1;38475 -1;39150 -1;39228 -1;39152 -1;39230 -1;39915 -1;39976 -1;35461 -1;40358 -1;40400 -1;40455 -1;40401 -1;40456 -1;40497 -1;40543 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09137 B10944.156;21952 B10944.214;22941 B10944.165;26619 B10944.194;27085 B10944.166;26623 B10944.215;27089 B10944.167;30994 B10944.195;31168 B10944.168;25324 B10944.208;30471 B10944.169;35145 B10944.196;36883 B10944.170;35158 B10944.209;36887 B10944.171;38018 B10944.197;38047 B10944.172;32356 B10944.216;38475 B10944.181;39150 B10944.202;39228 B10944.182;39152 B10944.217;39230 B10944.183;39915 B10944.203;39976 B10944.184;35461 B10944.212;40358 B10944.185;40400 B10944.204;40455 B10944.186;40401 B10944.213;40456 B10944.187;40497 B10944.205;40543 B10944.188"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09135 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-14232489) 67108864, degreeTerms% "09135 1;09136 -1;30399 -1;34782 -1;34942 -1;35262 -1;34950 -1;35263 -1;35885 -1;36009 -1;32335 -1;38474 -1;39149 -1;39227 -1;39151 -1;39229 -1;39914 -1;39975 -1;32356 -1;38475 -1;39150 -1;39228 -1;39152 -1;39230 -1;39915 -1;39976 -1;35461 -1;40358 -1;40400 -1;40455 -1;40401 -1;40456 -1;40497 -1;40543 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09136 B10944.156;30399 B10944.218;34782 B10944.173;34942 B10944.198;35262 B10944.174;34950 B10944.219;35263 B10944.175;35885 B10944.199;36009 B10944.176;32335 B10944.210;38474 B10944.177;39149 B10944.200;39227 B10944.178;39151 B10944.211;39229 B10944.179;39914 B10944.201;39975 B10944.180;32356 B10944.216;38475 B10944.181;39150 B10944.202;39228 B10944.182;39152 B10944.217;39230 B10944.183;39915 B10944.203;39976 B10944.184;35461 B10944.212;40358 B10944.185;40400 B10944.204;40455 B10944.186;40401 B10944.213;40456 B10944.187;40497 B10944.205;40543 B10944.188"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03263 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-238043) 16777216, degreeTerms% "03263 1;03264 -1;09146 -1;11080 -2;11774 -1;13028 -2;14784 -4;15425 -2;14534 -1;15252 -2;15695 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03264 B10944.124;09146 B10944.125;13028 B10944.126;13028 B10944.127;14534 B10944.237;11080 B10944.129;14784 B10944.238;14784 B10944.222;15252 B10944.132;11080 B10944.133;14784 B10944.239;14784 B10944.223;15252 B10944.136;11774 B10944.137;15425 B10944.224;15425 B10944.225;15695 B10944.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03263 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-204889) 33554432, degreeTerms% "03263 1;03266 -1;08394 -1;11080 -1;10974 -1;11774 -1;10658 -2;14784 -2;14026 -2;15425 -2;11596 -1;15252 -1;14390 -1;15695 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03266 B10944.141;08394 B10944.142;10658 B10944.143;10658 B10944.144;11596 B10944.145;10974 B10944.146;14026 B10944.147;14026 B10944.148;14390 B10944.149;11080 B10944.129;14784 B10944.238;14784 B10944.222;15252 B10944.132;11774 B10944.137;15425 B10944.224;15425 B10944.225;15695 B10944.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-204889) 33554432, degreeTerms% "03263 1;03266 -1;08394 -1;11080 -1;10974 -1;11774 -1;10658 -2;14784 -2;14026 -2;15425 -2;11596 -1;15252 -1;14390 -1;15695 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03263 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (12179) 67108864, degreeTerms% "03263 1;03270 -1;06807 -1;13028 -1;10658 -2;14784 -2;14026 -1;15425 -1;08134 -1;14534 -1;11596 -2;15252 -2;14390 -1;15695 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03270 B10944.220;06807 B10944.150;08134 B10944.240;10658 B10944.143;11596 B10944.145;10658 B10944.152;11596 B10944.153;14026 B10944.147;14390 B10944.149;13028 B10944.126;14534 B10944.237;14784 B10944.238;15252 B10944.132;14784 B10944.239;15252 B10944.136;15425 B10944.224;15695 B10944.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (12179) 67108864, degreeTerms% "03263 1;03270 -1;06807 -1;13028 -1;10658 -2;14784 -2;14026 -1;15425 -1;08134 -1;14534 -1;11596 -2;15252 -2;14390 -1;15695 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows11072
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11088

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09142 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-224673) 33554432, degreeTerms% "09142 1;09146 -1;17861 -1;19747 -2;21035 -1;22951 -2;27097 -4;31170 -2;30484 -1;36900 -2;38059 -1;34790 -1;35274 -2;36018 -1;38485 -2;39252 -4;39995 -2;40359 -1;40457 -2;40544 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09146 B10944.156;17861 B10944.157;19747 B10944.158;19747 B10944.159;21035 B10944.160;22951 B10944.161;27097 B10944.162;27097 B10944.163;31170 B10944.164;22951 B10944.165;27097 B10944.166;27097 B10944.167;31170 B10944.168;30484 B10944.169;36900 B10944.170;36900 B10944.171;38059 B10944.172;34790 B10944.173;35274 B10944.174;35274 B10944.175;36018 B10944.176;38485 B10944.177;39252 B10944.178;39252 B10944.179;39995 B10944.180;38485 B10944.181;39252 B10944.182;39252 B10944.183;39995 B10944.184;40359 B10944.185;40457 B10944.186;40457 B10944.187;40544 B10944.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09142 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-96385) 67108864, degreeTerms% "09142 1;09145 -1;18859 -1;19747 -1;20942 -1;21035 -1;26631 -2;27097 -2;30996 -2;31170 -2;35159 -1;36900 -1;38019 -1;38059 -1;34927 -1;35274 -1;35894 -1;36018 -1;39174 -2;39252 -2;39934 -2;39995 -2;40402 -1;40457 -1;40498 -1;40544 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09145 B10944.189;18859 B10944.190;19747 B10944.158;20942 B10944.191;21035 B10944.160;26631 B10944.192;27097 B10944.162;30996 B10944.193;31170 B10944.164;26631 B10944.194;27097 B10944.166;30996 B10944.195;31170 B10944.168;35159 B10944.196;36900 B10944.170;38019 B10944.197;38059 B10944.172;34927 B10944.198;35274 B10944.174;35894 B10944.199;36018 B10944.176;39174 B10944.200;39252 B10944.178;39934 B10944.201;39995 B10944.180;39174 B10944.202;39252 B10944.182;39934 B10944.203;39995 B10944.184;40402 B10944.204;40457 B10944.186;40498 B10944.205;40544 B10944.188"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-96385) 67108864, degreeTerms% "09142 1;09145 -1;18859 -1;19747 -1;20942 -1;21035 -1;26631 -2;27097 -2;30996 -2;31170 -2;35159 -1;36900 -1;38019 -1;38059 -1;34927 -1;35274 -1;35894 -1;36018 -1;39174 -2;39252 -2;39934 -2;39995 -2;40402 -1;40457 -1;40498 -1;40544 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09142 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1737) 33554432, degreeTerms% "09142 1;09144 -1;21957 -1;22951 -1;26631 -2;27097 -2;30996 -1;31170 -1;25332 -1;30484 -1;35159 -2;36900 -2;38019 -1;38059 -1;32369 -1;38485 -1;39174 -2;39252 -2;39934 -1;39995 -1;35473 -1;40359 -1;40402 -2;40457 -2;40498 -1;40544 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09144 B10944.221;21957 B10944.206;22951 B10944.161;26631 B10944.192;27097 B10944.162;26631 B10944.207;27097 B10944.163;30996 B10944.193;31170 B10944.164;25332 B10944.208;30484 B10944.169;35159 B10944.196;36900 B10944.170;35159 B10944.209;36900 B10944.171;38019 B10944.197;38059 B10944.172;32369 B10944.210;38485 B10944.177;39174 B10944.200;39252 B10944.178;39174 B10944.211;39252 B10944.179;39934 B10944.201;39995 B10944.180;35473 B10944.212;40359 B10944.185;40402 B10944.204;40457 B10944.186;40402 B10944.213;40457 B10944.187;40498 B10944.205;40544 B10944.188"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (1737) 33554432, degreeTerms% "09142 1;09144 -1;21957 -1;22951 -1;26631 -2;27097 -2;30996 -1;31170 -1;25332 -1;30484 -1;35159 -2;36900 -2;38019 -1;38059 -1;32369 -1;38485 -1;39174 -2;39252 -2;39934 -1;39995 -1;35473 -1;40359 -1;40402 -2;40457 -2;40498 -1;40544 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09142 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (5943) 2097152, degreeTerms% "09142 1;09143 -1;30416 -1;34790 -1;34927 -2;35274 -2;35894 -1;36018 -1;32369 -2;38485 -2;39174 -4;39252 -4;39934 -2;39995 -2;35473 -1;40359 -1;40402 -2;40457 -2;40498 -1;40544 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09143 B10944.156;30416 B10944.218;34790 B10944.173;34927 B10944.198;35274 B10944.174;34927 B10944.219;35274 B10944.175;35894 B10944.199;36018 B10944.176;32369 B10944.210;38485 B10944.177;39174 B10944.200;39252 B10944.178;39174 B10944.211;39252 B10944.179;39934 B10944.201;39995 B10944.180;32369 B10944.216;38485 B10944.181;39174 B10944.202;39252 B10944.182;39174 B10944.217;39252 B10944.183;39934 B10944.203;39995 B10944.184;35473 B10944.212;40359 B10944.185;40402 B10944.204;40457 B10944.186;40402 B10944.213;40457 B10944.187;40498 B10944.205;40544 B10944.188"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03198 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-394851) 8388608, degreeTerms% "03198 1;03199 -1;09153 -1;11087 -1;11113 -1;11779 -1;12927 -1;14699 -1;14798 -1;15431 -1;13022 -1;14731 -1;14823 -1;15437 -1;14522 -1;15185 -1;15234 -1;15671 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03199 B10944.124;09153 B10944.125;12927 B10944.126;13022 B10944.127;14522 B10944.237;11087 B10944.129;14699 B10944.238;14731 B10944.222;15185 B10944.132;11113 B10944.133;14798 B10944.239;14823 B10944.223;15234 B10944.227;11779 B10944.137;15431 B10944.224;15437 B10944.225;15671 B10944.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03198 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-690519) 67108864, degreeTerms% "03198 1;03204 -1;08352 -1;11087 -1;10980 -1;11779 -1;10448 -1;14699 -1;13875 -1;15431 -1;10630 -1;14731 -1;13986 -1;15437 -1;11519 -1;15185 -1;14362 -1;15671 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03204 B10944.124;08352 B10944.142;10448 B10944.143;10630 B10944.144;11519 B10944.145;10980 B10944.146;13875 B10944.147;13986 B10944.148;14362 B10944.149;11087 B10944.129;14699 B10944.238;14731 B10944.222;15185 B10944.132;11779 B10944.137;15431 B10944.224;15437 B10944.225;15671 B10944.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03198 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-86051) 8388608, degreeTerms% "03198 1;03201 -1;08406 -1;11113 -1;10980 -1;11779 -1;10504 -1;14798 -1;13875 -1;15431 -1;10672 -1;14823 -1;13986 -1;15437 -1;11564 -1;15234 -1;14362 -1;15671 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03201 B10944.124;08406 B10944.228;10504 B10944.152;10672 B10944.155;11564 B10944.153;10980 B10944.146;13875 B10944.147;13986 B10944.148;14362 B10944.149;11113 B10944.133;14798 B10944.239;14823 B10944.223;15234 B10944.227;11779 B10944.137;15431 B10944.224;15437 B10944.225;15671 B10944.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03198 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1054339) 67108864, degreeTerms% "03198 1;03213 -1;06705 -1;12927 -1;10448 -1;14699 -1;10504 -1;14798 -1;13875 -1;15431 -1;08102 -1;14522 -1;11519 -1;15185 -1;11564 -1;15234 -1;14362 -1;15671 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03213 B10944.124;06705 B10944.150;08102 B10944.240;10448 B10944.143;11519 B10944.145;10504 B10944.152;11564 B10944.153;13875 B10944.147;14362 B10944.149;12927 B10944.126;14522 B10944.237;14699 B10944.238;15185 B10944.132;14798 B10944.239;15234 B10944.227;15431 B10944.224;15671 B10944.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03198 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3065307) 67108864, degreeTerms% "03198 1;03208 -1;06788 -1;13022 -1;10630 -1;14731 -1;10672 -1;14823 -1;13986 -1;15437 -1;08102 -1;14522 -1;11519 -1;15185 -1;11564 -1;15234 -1;14362 -1;15671 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03208 B10944.124;06788 B10944.154;08102 B10944.240;10630 B10944.144;11519 B10944.145;10672 B10944.155;11564 B10944.153;13986 B10944.148;14362 B10944.149;13022 B10944.127;14522 B10944.237;14731 B10944.222;15185 B10944.132;14823 B10944.223;15234 B10944.227;15437 B10944.225;15671 B10944.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09147 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (250309) 33554432, degreeTerms% "09147 1;09153 -1;17862 -1;19748 -1;19750 -1;21036 -1;22945 -1;27091 -1;27100 -1;31171 -1;22952 -1;27098 -1;27102 -1;31172 -1;30480 -1;36891 -1;36902 -1;38060 -1;34791 -1;35276 -1;35277 -1;36020 -1;38486 -1;39253 -1;39255 -1;39996 -1;38487 -1;39254 -1;39256 -1;39997 -1;40360 -1;40458 -1;40459 -1;40545 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09153 B10944.156;17862 B10944.157;19748 B10944.158;19750 B10944.159;21036 B10944.160;22945 B10944.161;27091 B10944.162;27100 B10944.163;31171 B10944.164;22952 B10944.165;27098 B10944.166;27102 B10944.167;31172 B10944.168;30480 B10944.169;36891 B10944.170;36902 B10944.171;38060 B10944.172;34791 B10944.173;35276 B10944.174;35277 B10944.175;36020 B10944.176;38486 B10944.177;39253 B10944.178;39255 B10944.179;39996 B10944.180;38487 B10944.181;39254 B10944.182;39256 B10944.183;39997 B10944.184;40360 B10944.185;40458 B10944.186;40459 B10944.187;40545 B10944.188"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09147 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-531619) 67108864, degreeTerms% "09147 1;09152 -1;18860 -1;19748 -1;20943 -1;21036 -1;26625 -1;27091 -1;30997 -1;31171 -1;26632 -1;27098 -1;30999 -1;31172 -1;35144 -1;36891 -1;38021 -1;38060 -1;34929 -1;35276 -1;35896 -1;36020 -1;39175 -1;39253 -1;39935 -1;39996 -1;39176 -1;39254 -1;39936 -1;39997 -1;40403 -1;40458 -1;40499 -1;40545 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09152 B10944.156;18860 B10944.190;19748 B10944.158;20943 B10944.191;21036 B10944.160;26625 B10944.192;27091 B10944.162;30997 B10944.193;31171 B10944.164;26632 B10944.194;27098 B10944.166;30999 B10944.195;31172 B10944.168;35144 B10944.196;36891 B10944.170;38021 B10944.197;38060 B10944.172;34929 B10944.198;35276 B10944.174;35896 B10944.199;36020 B10944.176;39175 B10944.200;39253 B10944.178;39935 B10944.201;39996 B10944.180;39176 B10944.202;39254 B10944.182;39936 B10944.203;39997 B10944.184;40403 B10944.204;40458 B10944.186;40499 B10944.205;40545 B10944.188"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09147 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-830507) 33554432, degreeTerms% "09147 1;09151 -1;18864 -1;19750 -1;20943 -1;21036 -1;26634 -1;27100 -1;30997 -1;31171 -1;26636 -1;27102 -1;30999 -1;31172 -1;35156 -1;36902 -1;38021 -1;38060 -1;34932 -1;35277 -1;35896 -1;36020 -1;39177 -1;39255 -1;39935 -1;39996 -1;39178 -1;39256 -1;39936 -1;39997 -1;40404 -1;40459 -1;40499 -1;40545 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09151 B10944.156;18864 B10944.229;19750 B10944.159;20943 B10944.191;21036 B10944.160;26634 B10944.207;27100 B10944.163;30997 B10944.193;31171 B10944.164;26636 B10944.215;27102 B10944.167;30999 B10944.195;31172 B10944.168;35156 B10944.209;36902 B10944.171;38021 B10944.197;38060 B10944.172;34932 B10944.219;35277 B10944.175;35896 B10944.199;36020 B10944.176;39177 B10944.211;39255 B10944.179;39935 B10944.201;39996 B10944.180;39178 B10944.217;39256 B10944.183;39936 B10944.203;39997 B10944.184;40404 B10944.213;40459 B10944.187;40499 B10944.205;40545 B10944.188"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09147 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-46437) 67108864, degreeTerms% "09147 1;09150 -1;21941 -1;22945 -1;26625 -1;27091 -1;26634 -1;27100 -1;30997 -1;31171 -1;25325 -1;30480 -1;35144 -1;36891 -1;35156 -1;36902 -1;38021 -1;38060 -1;32340 -1;38486 -1;39175 -1;39253 -1;39177 -1;39255 -1;39935 -1;39996 -1;35462 -1;40360 -1;40403 -1;40458 -1;40404 -1;40459 -1;40499 -1;40545 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09150 B10944.156;21941 B10944.206;22945 B10944.161;26625 B10944.192;27091 B10944.162;26634 B10944.207;27100 B10944.163;30997 B10944.193;31171 B10944.164;25325 B10944.208;30480 B10944.169;35144 B10944.196;36891 B10944.170;35156 B10944.209;36902 B10944.171;38021 B10944.197;38060 B10944.172;32340 B10944.210;38486 B10944.177;39175 B10944.200;39253 B10944.178;39177 B10944.211;39255 B10944.179;39935 B10944.201;39996 B10944.180;35462 B10944.212;40360 B10944.185;40403 B10944.204;40458 B10944.186;40404 B10944.213;40459 B10944.187;40499 B10944.205;40545 B10944.188"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09147 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-160451) 67108864, degreeTerms% "09147 1;09149 -1;21956 -1;22952 -1;26632 -1;27098 -1;26636 -1;27102 -1;30999 -1;31172 -1;25325 -1;30480 -1;35144 -1;36891 -1;35156 -1;36902 -1;38021 -1;38060 -1;32366 -1;38487 -1;39176 -1;39254 -1;39178 -1;39256 -1;39936 -1;39997 -1;35462 -1;40360 -1;40403 -1;40458 -1;40404 -1;40459 -1;40499 -1;40545 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09149 B10944.156;21956 B10944.214;22952 B10944.165;26632 B10944.194;27098 B10944.166;26636 B10944.215;27102 B10944.167;30999 B10944.195;31172 B10944.168;25325 B10944.208;30480 B10944.169;35144 B10944.196;36891 B10944.170;35156 B10944.209;36902 B10944.171;38021 B10944.197;38060 B10944.172;32366 B10944.216;38487 B10944.181;39176 B10944.202;39254 B10944.182;39178 B10944.217;39256 B10944.183;39936 B10944.203;39997 B10944.184;35462 B10944.212;40360 B10944.185;40403 B10944.204;40458 B10944.186;40404 B10944.213;40459 B10944.187;40499 B10944.205;40545 B10944.188"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11088
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11104

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09147 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-184395) 33554432, degreeTerms% "09147 1;09148 -1;30412 -1;34791 -1;34929 -1;35276 -1;34932 -1;35277 -1;35896 -1;36020 -1;32340 -1;38486 -1;39175 -1;39253 -1;39177 -1;39255 -1;39935 -1;39996 -1;32366 -1;38487 -1;39176 -1;39254 -1;39178 -1;39256 -1;39936 -1;39997 -1;35462 -1;40360 -1;40403 -1;40458 -1;40404 -1;40459 -1;40499 -1;40545 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09148 B10944.156;30412 B10944.218;34791 B10944.173;34929 B10944.198;35276 B10944.174;34932 B10944.219;35277 B10944.175;35896 B10944.199;36020 B10944.176;32340 B10944.210;38486 B10944.177;39175 B10944.200;39253 B10944.178;39177 B10944.211;39255 B10944.179;39935 B10944.201;39996 B10944.180;32366 B10944.216;38487 B10944.181;39176 B10944.202;39254 B10944.182;39178 B10944.217;39256 B10944.183;39936 B10944.203;39997 B10944.184;35462 B10944.212;40360 B10944.185;40403 B10944.204;40458 B10944.186;40404 B10944.213;40459 B10944.187;40499 B10944.205;40545 B10944.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03090 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1690165) 67108864, degreeTerms% "03090 1;03091 -1;09160 -1;11120 -1;11248 -1;11790 -1;12879 -1;14686 -1;14829 -1;15455 -1;13009 -1;14724 -1;14872 -1;15488 -1;14493 -1;15128 -1;15198 -1;15633 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03091 B10944.124;09160 B10944.125;12879 B10944.126;13009 B10944.127;14493 B10944.237;11120 B10944.129;14686 B10944.130;14724 B10944.222;15128 B10944.132;11248 B10944.133;14829 B10944.134;14872 B10944.135;15198 B10944.227;11790 B10944.137;15455 B10944.138;15488 B10944.225;15633 B10944.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03090 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2918779) 67108864, degreeTerms% "03090 1;03096 -1;08339 -1;11120 -1;10999 -1;11790 -1;10413 -1;14686 -1;13827 -1;15455 -1;10623 -1;14724 -1;13966 -1;15488 -1;11482 -1;15128 -1;14328 -1;15633 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03096 B10944.124;08339 B10944.142;10413 B10944.143;10623 B10944.144;11482 B10944.145;10999 B10944.146;13827 B10944.147;13966 B10944.148;14328 B10944.149;11120 B10944.129;14686 B10944.130;14724 B10944.222;15128 B10944.132;11790 B10944.137;15455 B10944.138;15488 B10944.225;15633 B10944.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03090 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-748893) 67108864, degreeTerms% "03090 1;03093 -1;08440 -1;11248 -1;10999 -1;11790 -1;10476 -1;14829 -1;13827 -1;15455 -1;10707 -1;14872 -1;13966 -1;15488 -1;11526 -1;15198 -1;14328 -1;15633 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03093 B10944.124;08440 B10944.228;10476 B10944.152;10707 B10944.155;11526 B10944.153;10999 B10944.146;13827 B10944.147;13966 B10944.148;14328 B10944.149;11248 B10944.133;14829 B10944.134;14872 B10944.135;15198 B10944.227;11790 B10944.137;15455 B10944.138;15488 B10944.225;15633 B10944.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03090 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-482877) 16777216, degreeTerms% "03090 1;03105 -1;06657 -1;12879 -1;10413 -1;14686 -1;10476 -1;14829 -1;13827 -1;15455 -1;08068 -1;14493 -1;11482 -1;15128 -1;11526 -1;15198 -1;14328 -1;15633 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03105 B10944.124;06657 B10944.150;08068 B10944.240;10413 B10944.143;11482 B10944.145;10476 B10944.152;11526 B10944.153;13827 B10944.147;14328 B10944.149;12879 B10944.126;14493 B10944.237;14686 B10944.130;15128 B10944.132;14829 B10944.134;15198 B10944.227;15455 B10944.138;15633 B10944.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03090 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-963379) 33554432, degreeTerms% "03090 1;03100 -1;06768 -1;13009 -1;10623 -1;14724 -1;10707 -1;14872 -1;13966 -1;15488 -1;08068 -1;14493 -1;11482 -1;15128 -1;11526 -1;15198 -1;14328 -1;15633 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03100 B10944.124;06768 B10944.154;08068 B10944.240;10623 B10944.144;11482 B10944.145;10707 B10944.155;11526 B10944.153;13966 B10944.148;14328 B10944.149;13009 B10944.127;14493 B10944.237;14724 B10944.222;15128 B10944.132;14872 B10944.135;15198 B10944.227;15488 B10944.225;15633 B10944.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09154 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2288811) 33554432, degreeTerms% "09154 1;09160 -1;17863 -1;19751 -1;19758 -1;21037 -1;22942 -1;27090 -1;27112 -1;31174 -1;22953 -1;27103 -1;27117 -1;31181 -1;30474 -1;36888 -1;36907 -1;38061 -1;34793 -1;35283 -1;35288 -1;36027 -1;38488 -1;39257 -1;39264 -1;39998 -1;38492 -1;39261 -1;39266 -1;40002 -1;40361 -1;40460 -1;40464 -1;40546 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09160 B10944.156;17863 B10944.157;19751 B10944.158;19758 B10944.159;21037 B10944.160;22942 B10944.161;27090 B10944.162;27112 B10944.163;31174 B10944.164;22953 B10944.165;27103 B10944.166;27117 B10944.167;31181 B10944.168;30474 B10944.169;36888 B10944.170;36907 B10944.171;38061 B10944.172;34793 B10944.173;35283 B10944.174;35288 B10944.175;36027 B10944.176;38488 B10944.177;39257 B10944.178;39264 B10944.179;39998 B10944.180;38492 B10944.181;39261 B10944.182;39266 B10944.183;40002 B10944.184;40361 B10944.185;40460 B10944.186;40464 B10944.187;40546 B10944.188"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09154 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1980615) 33554432, degreeTerms% "09154 1;09159 -1;18865 -1;19751 -1;20945 -1;21037 -1;26624 -1;27090 -1;31001 -1;31174 -1;26637 -1;27103 -1;31013 -1;31181 -1;35138 -1;36888 -1;38023 -1;38061 -1;34940 -1;35283 -1;35903 -1;36027 -1;39179 -1;39257 -1;39937 -1;39998 -1;39183 -1;39261 -1;39941 -1;40002 -1;40405 -1;40460 -1;40500 -1;40546 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09159 B10944.156;18865 B10944.190;19751 B10944.158;20945 B10944.191;21037 B10944.160;26624 B10944.192;27090 B10944.162;31001 B10944.193;31174 B10944.164;26637 B10944.194;27103 B10944.166;31013 B10944.195;31181 B10944.168;35138 B10944.196;36888 B10944.170;38023 B10944.197;38061 B10944.172;34940 B10944.198;35283 B10944.174;35903 B10944.199;36027 B10944.176;39179 B10944.200;39257 B10944.178;39937 B10944.201;39998 B10944.180;39183 B10944.202;39261 B10944.182;39941 B10944.203;40002 B10944.184;40405 B10944.204;40460 B10944.186;40500 B10944.205;40546 B10944.188"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09154 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3237243) 67108864, degreeTerms% "09154 1;09158 -1;18884 -1;19758 -1;20945 -1;21037 -1;26646 -1;27112 -1;31001 -1;31174 -1;26651 -1;27117 -1;31013 -1;31181 -1;35152 -1;36907 -1;38023 -1;38061 -1;34957 -1;35288 -1;35903 -1;36027 -1;39186 -1;39264 -1;39937 -1;39998 -1;39188 -1;39266 -1;39941 -1;40002 -1;40409 -1;40464 -1;40500 -1;40546 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09158 B10944.156;18884 B10944.229;19758 B10944.159;20945 B10944.191;21037 B10944.160;26646 B10944.207;27112 B10944.163;31001 B10944.193;31174 B10944.164;26651 B10944.215;27117 B10944.167;31013 B10944.195;31181 B10944.168;35152 B10944.209;36907 B10944.171;38023 B10944.197;38061 B10944.172;34957 B10944.219;35288 B10944.175;35903 B10944.199;36027 B10944.176;39186 B10944.211;39264 B10944.179;39937 B10944.201;39998 B10944.180;39188 B10944.217;39266 B10944.183;39941 B10944.203;40002 B10944.184;40409 B10944.213;40464 B10944.187;40500 B10944.205;40546 B10944.188"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09154 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-738089) 67108864, degreeTerms% "09154 1;09157 -1;21934 -1;22942 -1;26624 -1;27090 -1;26646 -1;27112 -1;31001 -1;31174 -1;25318 -1;30474 -1;35138 -1;36888 -1;35152 -1;36907 -1;38023 -1;38061 -1;32331 -1;38488 -1;39179 -1;39257 -1;39186 -1;39264 -1;39937 -1;39998 -1;35455 -1;40361 -1;40405 -1;40460 -1;40409 -1;40464 -1;40500 -1;40546 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09157 B10944.156;21934 B10944.206;22942 B10944.161;26624 B10944.192;27090 B10944.162;26646 B10944.207;27112 B10944.163;31001 B10944.193;31174 B10944.164;25318 B10944.208;30474 B10944.169;35138 B10944.196;36888 B10944.170;35152 B10944.209;36907 B10944.171;38023 B10944.197;38061 B10944.172;32331 B10944.210;38488 B10944.177;39179 B10944.200;39257 B10944.178;39186 B10944.211;39264 B10944.179;39937 B10944.201;39998 B10944.180;35455 B10944.212;40361 B10944.185;40405 B10944.204;40460 B10944.186;40409 B10944.213;40464 B10944.187;40500 B10944.205;40546 B10944.188"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09154 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1765383) 67108864, degreeTerms% "09154 1;09156 -1;21954 -1;22953 -1;26637 -1;27103 -1;26651 -1;27117 -1;31013 -1;31181 -1;25318 -1;30474 -1;35138 -1;36888 -1;35152 -1;36907 -1;38023 -1;38061 -1;32363 -1;38492 -1;39183 -1;39261 -1;39188 -1;39266 -1;39941 -1;40002 -1;35455 -1;40361 -1;40405 -1;40460 -1;40409 -1;40464 -1;40500 -1;40546 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09156 B10944.156;21954 B10944.214;22953 B10944.165;26637 B10944.194;27103 B10944.166;26651 B10944.215;27117 B10944.167;31013 B10944.195;31181 B10944.168;25318 B10944.208;30474 B10944.169;35138 B10944.196;36888 B10944.170;35152 B10944.209;36907 B10944.171;38023 B10944.197;38061 B10944.172;32363 B10944.216;38492 B10944.181;39183 B10944.202;39261 B10944.182;39188 B10944.217;39266 B10944.183;39941 B10944.203;40002 B10944.184;35455 B10944.212;40361 B10944.185;40405 B10944.204;40460 B10944.186;40409 B10944.213;40464 B10944.187;40500 B10944.205;40546 B10944.188"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09154 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1890889) 67108864, degreeTerms% "09154 1;09155 -1;30406 -1;34793 -1;34940 -1;35283 -1;34957 -1;35288 -1;35903 -1;36027 -1;32331 -1;38488 -1;39179 -1;39257 -1;39186 -1;39264 -1;39937 -1;39998 -1;32363 -1;38492 -1;39183 -1;39261 -1;39188 -1;39266 -1;39941 -1;40002 -1;35455 -1;40361 -1;40405 -1;40460 -1;40409 -1;40464 -1;40500 -1;40546 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09155 B10944.156;30406 B10944.218;34793 B10944.173;34940 B10944.198;35283 B10944.174;34957 B10944.219;35288 B10944.175;35903 B10944.199;36027 B10944.176;32331 B10944.210;38488 B10944.177;39179 B10944.200;39257 B10944.178;39186 B10944.211;39264 B10944.179;39937 B10944.201;39998 B10944.180;32363 B10944.216;38492 B10944.181;39183 B10944.202;39261 B10944.182;39188 B10944.217;39266 B10944.183;39941 B10944.203;40002 B10944.184;35455 B10944.212;40361 B10944.185;40405 B10944.204;40460 B10944.186;40409 B10944.213;40464 B10944.187;40500 B10944.205;40546 B10944.188"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03148 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2196667) 67108864, degreeTerms% "03148 1;03149 -1;09166 -1;11126 -1;11254 -1;11796 -1;12913 -2;14692 -2;14847 -2;15468 -2;14509 -1;15154 -1;15210 -1;15653 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03149 B10944.124;09166 B10944.125;12913 B10944.126;12913 B10944.127;14509 B10944.237;11126 B10944.129;14692 B10944.238;14692 B10944.222;15154 B10944.132;11254 B10944.133;14847 B10944.134;14847 B10944.135;15210 B10944.227;11796 B10944.137;15468 B10944.224;15468 B10944.225;15653 B10944.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03148 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4133399) 67108864, degreeTerms% "03148 1;03154 -1;08346 -1;11126 -1;11005 -1;11796 -1;10441 -2;14692 -2;13854 -2;15468 -2;11501 -1;15154 -1;14346 -1;15653 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03154 B10944.124;08346 B10944.142;10441 B10944.143;10441 B10944.144;11501 B10944.145;11005 B10944.146;13854 B10944.147;13854 B10944.148;14346 B10944.149;11126 B10944.129;14692 B10944.238;14692 B10944.222;15154 B10944.132;11796 B10944.137;15468 B10944.224;15468 B10944.225;15653 B10944.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03148 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-789081) 67108864, degreeTerms% "03148 1;03151 -1;08454 -1;11254 -1;11005 -1;11796 -1;10518 -2;14847 -2;13854 -2;15468 -2;11546 -1;15210 -1;14346 -1;15653 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03151 B10944.124;08454 B10944.228;10518 B10944.152;10518 B10944.155;11546 B10944.153;11005 B10944.146;13854 B10944.147;13854 B10944.148;14346 B10944.149;11254 B10944.133;14847 B10944.134;14847 B10944.135;15210 B10944.227;11796 B10944.137;15468 B10944.224;15468 B10944.225;15653 B10944.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03148 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-443869) 16777216, degreeTerms% "03148 1;03158 -1;06684 -1;12913 -1;10441 -1;14692 -1;10518 -1;14847 -1;13854 -1;15468 -1;08086 -1;14509 -1;11501 -1;15154 -1;11546 -1;15210 -1;14346 -1;15653 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03158 B10944.220;06684 B10944.150;08086 B10944.240;10441 B10944.143;11501 B10944.145;10518 B10944.152;11546 B10944.153;13854 B10944.147;14346 B10944.149;12913 B10944.126;14509 B10944.237;14692 B10944.238;15154 B10944.132;14847 B10944.134;15210 B10944.227;15468 B10944.224;15653 B10944.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11104
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11120

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03148 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-443869) 16777216, degreeTerms% "03148 1;03158 -1;06684 -1;12913 -1;10441 -1;14692 -1;10518 -1;14847 -1;13854 -1;15468 -1;08086 -1;14509 -1;11501 -1;15154 -1;11546 -1;15210 -1;14346 -1;15653 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03158 B10944.220;06684 B10944.150;08086 B10944.240;10441 B10944.143;11501 B10944.145;10518 B10944.152;11546 B10944.153;13854 B10944.147;14346 B10944.149;12913 B10944.126;14509 B10944.237;14692 B10944.238;15154 B10944.132;14847 B10944.134;15210 B10944.227;15468 B10944.224;15653 B10944.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09161 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3594415) 67108864, degreeTerms% "09161 1;09166 -1;17864 -1;19752 -1;19759 -1;21038 -1;22946 -2;27092 -2;27114 -2;31176 -2;30477 -1;36889 -1;36908 -1;38062 -1;34794 -1;35284 -1;35289 -1;36028 -1;38489 -2;39258 -2;39265 -2;39999 -2;40362 -1;40461 -1;40465 -1;40547 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09166 B10944.156;17864 B10944.157;19752 B10944.158;19759 B10944.159;21038 B10944.160;22946 B10944.161;27092 B10944.162;27114 B10944.163;31176 B10944.164;22946 B10944.165;27092 B10944.166;27114 B10944.167;31176 B10944.168;30477 B10944.169;36889 B10944.170;36908 B10944.171;38062 B10944.172;34794 B10944.173;35284 B10944.174;35289 B10944.175;36028 B10944.176;38489 B10944.177;39258 B10944.178;39265 B10944.179;39999 B10944.180;38489 B10944.181;39258 B10944.182;39265 B10944.183;39999 B10944.184;40362 B10944.185;40461 B10944.186;40465 B10944.187;40547 B10944.188"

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
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09161 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-130447) 4194304, degreeTerms% "09161 1;09165 -1;18866 -1;19752 -1;20946 -1;21038 -1;26626 -2;27092 -2;31003 -2;31176 -2;35141 -1;36889 -1;38024 -1;38062 -1;34941 -1;35284 -1;35904 -1;36028 -1;39180 -2;39258 -2;39938 -2;39999 -2;40406 -1;40461 -1;40501 -1;40547 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09165 B10944.156;18866 B10944.190;19752 B10944.158;20946 B10944.191;21038 B10944.160;26626 B10944.192;27092 B10944.162;31003 B10944.193;31176 B10944.164;26626 B10944.194;27092 B10944.166;31003 B10944.195;31176 B10944.168;35141 B10944.196;36889 B10944.170;38024 B10944.197;38062 B10944.172;34941 B10944.198;35284 B10944.174;35904 B10944.199;36028 B10944.176;39180 B10944.200;39258 B10944.178;39938 B10944.201;39999 B10944.180;39180 B10944.202;39258 B10944.182;39938 B10944.203;39999 B10944.184;40406 B10944.204;40461 B10944.186;40501 B10944.205;40547 B10944.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09161 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1644045) 67108864, degreeTerms% "09161 1;09164 -1;18885 -1;19759 -1;20946 -1;21038 -1;26648 -2;27114 -2;31003 -2;31176 -2;35154 -1;36908 -1;38024 -1;38062 -1;34958 -1;35289 -1;35904 -1;36028 -1;39187 -2;39265 -2;39938 -2;39999 -2;40410 -1;40465 -1;40501 -1;40547 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09164 B10944.156;18885 B10944.229;19759 B10944.159;20946 B10944.191;21038 B10944.160;26648 B10944.207;27114 B10944.163;31003 B10944.193;31176 B10944.164;26648 B10944.215;27114 B10944.167;31003 B10944.195;31176 B10944.168;35154 B10944.209;36908 B10944.171;38024 B10944.197;38062 B10944.172;34958 B10944.219;35289 B10944.175;35904 B10944.199;36028 B10944.176;39187 B10944.211;39265 B10944.179;39938 B10944.201;39999 B10944.180;39187 B10944.217;39265 B10944.183;39938 B10944.203;39999 B10944.184;40410 B10944.213;40465 B10944.187;40501 B10944.205;40547 B10944.188"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09161 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (177711) 33554432, degreeTerms% "09161 1;09163 -1;21939 -1;22946 -1;26626 -1;27092 -1;26648 -1;27114 -1;31003 -1;31176 -1;25321 -1;30477 -1;35141 -1;36889 -1;35154 -1;36908 -1;38024 -1;38062 -1;32337 -1;38489 -1;39180 -1;39258 -1;39187 -1;39265 -1;39938 -1;39999 -1;35458 -1;40362 -1;40406 -1;40461 -1;40410 -1;40465 -1;40501 -1;40547 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09163 B10944.221;21939 B10944.206;22946 B10944.161;26626 B10944.192;27092 B10944.162;26648 B10944.207;27114 B10944.163;31003 B10944.193;31176 B10944.164;25321 B10944.208;30477 B10944.169;35141 B10944.196;36889 B10944.170;35154 B10944.209;36908 B10944.171;38024 B10944.197;38062 B10944.172;32337 B10944.210;38489 B10944.177;39180 B10944.200;39258 B10944.178;39187 B10944.211;39265 B10944.179;39938 B10944.201;39999 B10944.180;35458 B10944.212;40362 B10944.185;40406 B10944.204;40461 B10944.186;40410 B10944.213;40465 B10944.187;40501 B10944.205;40547 B10944.188"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (177711) 33554432, degreeTerms% "09161 1;09163 -1;21939 -1;22946 -1;26626 -1;27092 -1;26648 -1;27114 -1;31003 -1;31176 -1;25321 -1;30477 -1;35141 -1;36889 -1;35154 -1;36908 -1;38024 -1;38062 -1;32337 -1;38489 -1;39180 -1;39258 -1;39187 -1;39265 -1;39938 -1;39999 -1;35458 -1;40362 -1;40406 -1;40461 -1;40410 -1;40465 -1;40501 -1;40547 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09161 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1813937) 33554432, degreeTerms% "09161 1;09162 -1;30409 -1;34794 -1;34941 -1;35284 -1;34958 -1;35289 -1;35904 -1;36028 -1;32337 -2;38489 -2;39180 -2;39258 -2;39187 -2;39265 -2;39938 -2;39999 -2;35458 -1;40362 -1;40406 -1;40461 -1;40410 -1;40465 -1;40501 -1;40547 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09162 B10944.156;30409 B10944.218;34794 B10944.173;34941 B10944.198;35284 B10944.174;34958 B10944.219;35289 B10944.175;35904 B10944.199;36028 B10944.176;32337 B10944.210;38489 B10944.177;39180 B10944.200;39258 B10944.178;39187 B10944.211;39265 B10944.179;39938 B10944.201;39999 B10944.180;32337 B10944.216;38489 B10944.181;39180 B10944.202;39258 B10944.182;39187 B10944.217;39265 B10944.183;39938 B10944.203;39999 B10944.184;35458 B10944.212;40362 B10944.185;40406 B10944.204;40461 B10944.186;40410 B10944.213;40465 B10944.187;40501 B10944.205;40547 B10944.188"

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03111 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2011991) 33554432, degreeTerms% "03111 1;03112 -1;09172 -1;11161 -2;11802 -1;12885 -1;14705 -2;15459 -1;13015 -1;14777 -2;15494 -1;14504 -1;15147 -2;15640 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03112 B10944.124;09172 B10944.125;12885 B10944.126;13015 B10944.127;14504 B10944.237;11161 B10944.129;14705 B10944.130;14777 B10944.222;15147 B10944.132;11161 B10944.133;14705 B10944.134;14777 B10944.223;15147 B10944.136;11802 B10944.137;15459 B10944.138;15494 B10944.225;15640 B10944.140"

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03111 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1467453) 67108864, degreeTerms% "03111 1;03114 -1;08366 -1;11161 -1;11019 -1;11802 -1;10420 -1;14705 -1;13834 -1;15459 -1;10644 -1;14777 -1;13973 -1;15494 -1;11488 -1;15147 -1;14334 -1;15640 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03114 B10944.141;08366 B10944.142;10420 B10944.143;10644 B10944.144;11488 B10944.145;11019 B10944.146;13834 B10944.147;13973 B10944.148;14334 B10944.149;11161 B10944.129;14705 B10944.130;14777 B10944.222;15147 B10944.132;11802 B10944.137;15459 B10944.138;15494 B10944.225;15640 B10944.140"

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-1467453) 67108864, degreeTerms% "03111 1;03114 -1;08366 -1;11161 -1;11019 -1;11802 -1;10420 -1;14705 -1;13834 -1;15459 -1;10644 -1;14777 -1;13973 -1;15494 -1;11488 -1;15147 -1;14334 -1;15640 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03111 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (271) 131072, degreeTerms% "03111 1;03122 -1;06664 -1;12885 -1;10420 -2;14705 -2;13834 -1;15459 -1;08074 -1;14504 -1;11488 -2;15147 -2;14334 -1;15640 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03122 B10944.124;06664 B10944.150;08074 B10944.240;10420 B10944.143;11488 B10944.145;10420 B10944.152;11488 B10944.153;13834 B10944.147;14334 B10944.149;12885 B10944.126;14504 B10944.237;14705 B10944.130;15147 B10944.132;14705 B10944.134;15147 B10944.136;15459 B10944.138;15640 B10944.140"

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

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03111 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-963561) 67108864, degreeTerms% "03111 1;03118 -1;06775 -1;13015 -1;10644 -2;14777 -2;13973 -1;15494 -1;08074 -1;14504 -1;11488 -2;15147 -2;14334 -1;15640 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03118 B10944.124;06775 B10944.154;08074 B10944.240;10644 B10944.144;11488 B10944.145;10644 B10944.155;11488 B10944.153;13973 B10944.148;14334 B10944.149;13015 B10944.127;14504 B10944.237;14777 B10944.222;15147 B10944.132;14777 B10944.223;15147 B10944.136;15494 B10944.225;15640 B10944.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09167 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-6402243) 67108864, degreeTerms% "09167 1;09172 -1;17865 -1;19754 -2;21039 -1;22943 -1;27094 -2;31177 -1;22954 -1;27107 -2;31182 -1;30475 -1;36893 -2;38063 -1;34795 -1;35285 -2;36029 -1;38490 -1;39259 -2;40000 -1;38493 -1;39263 -2;40003 -1;40363 -1;40462 -2;40548 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09172 B10944.156;17865 B10944.157;19754 B10944.158;19754 B10944.159;21039 B10944.160;22943 B10944.161;27094 B10944.162;27094 B10944.163;31177 B10944.164;22954 B10944.165;27107 B10944.166;27107 B10944.167;31182 B10944.168;30475 B10944.169;36893 B10944.170;36893 B10944.171;38063 B10944.172;34795 B10944.173;35285 B10944.174;35285 B10944.175;36029 B10944.176;38490 B10944.177;39259 B10944.178;39259 B10944.179;40000 B10944.180;38493 B10944.181;39263 B10944.182;39263 B10944.183;40003 B10944.184;40363 B10944.185;40462 B10944.186;40462 B10944.187;40548 B10944.188"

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
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09167 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-243887) 33554432, degreeTerms% "09167 1;09171 -1;18871 -1;19754 -1;20948 -1;21039 -1;26628 -1;27094 -1;31004 -1;31177 -1;26641 -1;27107 -1;31014 -1;31182 -1;35140 -1;36893 -1;38025 -1;38063 -1;34945 -1;35285 -1;35905 -1;36029 -1;39181 -1;39259 -1;39939 -1;40000 -1;39185 -1;39263 -1;39942 -1;40003 -1;40407 -1;40462 -1;40502 -1;40548 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09171 B10944.189;18871 B10944.190;19754 B10944.158;20948 B10944.191;21039 B10944.160;26628 B10944.192;27094 B10944.162;31004 B10944.193;31177 B10944.164;26641 B10944.194;27107 B10944.166;31014 B10944.195;31182 B10944.168;35140 B10944.196;36893 B10944.170;38025 B10944.197;38063 B10944.172;34945 B10944.198;35285 B10944.174;35905 B10944.199;36029 B10944.176;39181 B10944.200;39259 B10944.178;39939 B10944.201;40000 B10944.180;39185 B10944.202;39263 B10944.182;39942 B10944.203;40003 B10944.184;40407 B10944.204;40462 B10944.186;40502 B10944.205;40548 B10944.188"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-243887) 33554432, degreeTerms% "09167 1;09171 -1;18871 -1;19754 -1;20948 -1;21039 -1;26628 -1;27094 -1;31004 -1;31177 -1;26641 -1;27107 -1;31014 -1;31182 -1;35140 -1;36893 -1;38025 -1;38063 -1;34945 -1;35285 -1;35905 -1;36029 -1;39181 -1;39259 -1;39939 -1;40000 -1;39185 -1;39263 -1;39942 -1;40003 -1;40407 -1;40462 -1;40502 -1;40548 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09167 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-4433745) 67108864, degreeTerms% "09167 1;09170 -1;21935 -1;22943 -1;26628 -2;27094 -2;31004 -1;31177 -1;25319 -1;30475 -1;35140 -2;36893 -2;38025 -1;38063 -1;32332 -1;38490 -1;39181 -2;39259 -2;39939 -1;40000 -1;35456 -1;40363 -1;40407 -2;40462 -2;40502 -1;40548 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09170 B10944.156;21935 B10944.206;22943 B10944.161;26628 B10944.192;27094 B10944.162;26628 B10944.207;27094 B10944.163;31004 B10944.193;31177 B10944.164;25319 B10944.208;30475 B10944.169;35140 B10944.196;36893 B10944.170;35140 B10944.209;36893 B10944.171;38025 B10944.197;38063 B10944.172;32332 B10944.210;38490 B10944.177;39181 B10944.200;39259 B10944.178;39181 B10944.211;39259 B10944.179;39939 B10944.201;40000 B10944.180;35456 B10944.212;40363 B10944.185;40407 B10944.204;40462 B10944.186;40407 B10944.213;40462 B10944.187;40502 B10944.205;40548 B10944.188"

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

end EN.Certificate.ReplayDegreeRows.Rows11120
end
end
