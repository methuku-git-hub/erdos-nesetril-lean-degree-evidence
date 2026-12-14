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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14016
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P005
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P012
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P047
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P057
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P043
public import ENReplay.Keys.P058
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02405 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1310341) 67108864, degreeTerms% "02405 1;02416 -1;04690 -1;12512 -1;06974 -1;13371 -1;06987 -2;13377 -2;09462 -2;14308 -2;09482 -1;14322 -1;12277 -1;14487 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02416 B14016.14;04690 B14016.31;06974 B14016.32;06987 B14016.33;09462 B14016.34;06987 B14016.35;09462 B14016.36;09482 B14016.37;12277 B14016.38;12512 B14016.16;13371 B14016.18;13377 B14016.20;14308 B14016.22;13377 B14016.24;14308 B14016.26;14322 B14016.28;14487 B14016.30"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02405 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-112129) 33554432, degreeTerms% "02405 1;02412 -1;05914 -1;13066 -1;06974 -1;13371 -1;09035 -2;14032 -2;09462 -2;14308 -2;12205 -1;14395 -1;12277 -1;14487 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02412 B14016.14;05914 B14016.113;06974 B14016.32;09035 B14016.41;09462 B14016.34;09035 B14016.42;09462 B14016.36;12205 B14016.43;12277 B14016.38;13066 B14016.112;13371 B14016.18;14032 B14016.21;14308 B14016.22;14032 B14016.25;14308 B14016.26;14395 B14016.29;14487 B14016.30"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02405 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (648263) 67108864, degreeTerms% "02405 1;02408 -1;05943 -1;13103 -1;06987 -1;13377 -1;09035 -1;14032 -1;09462 -1;14308 -1;09063 -1;14046 -1;09482 -1;14322 -1;12205 -1;14395 -1;12277 -1;14487 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02408 B14016.124;05943 B14016.141;06987 B14016.33;09035 B14016.41;09462 B14016.34;09063 B14016.45;09482 B14016.37;12205 B14016.43;12277 B14016.38;13103 B14016.135;13377 B14016.20;14032 B14016.21;14308 B14016.22;14046 B14016.27;14322 B14016.28;14395 B14016.29;14487 B14016.30"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (648263) 67108864, degreeTerms% "02405 1;02408 -1;05943 -1;13103 -1;06987 -1;13377 -1;09035 -1;14032 -1;09462 -1;14308 -1;09063 -1;14046 -1;09482 -1;14322 -1;12205 -1;14395 -1;12277 -1;14487 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-493911) 67108864, degreeTerms% "12013 1;12018 -1;21571 -1;23240 -1;23268 -1;30933 -1;23272 -2;30935 -2;30998 -2;37917 -2;31010 -1;37923 -1;38020 -1;43679 -1;43748 -1;43833 -1;43858 -1;43918 -1;43861 -2;43919 -2;43969 -2;44030 -2;43971 -1;44032 -1;44083 -1;44147 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12018 B14016.46;21571 B14016.47;23240 B14016.48;23268 B14016.49;30933 B14016.50;23272 B14016.51;30935 B14016.52;30998 B14016.53;37917 B14016.54;23272 B14016.55;30935 B14016.56;30998 B14016.57;37917 B14016.58;31010 B14016.59;37923 B14016.60;38020 B14016.61;43679 B14016.62;43748 B14016.63;43833 B14016.64;43858 B14016.115;43918 B14016.66;43861 B14016.116;43919 B14016.68;43969 B14016.69;44030 B14016.70;43861 B14016.136;43919 B14016.72;43969 B14016.73;44030 B14016.74;43971 B14016.75;44032 B14016.76;44083 B14016.77;44147 B14016.78"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (97553) 16777216, degreeTerms% "12013 1;12017 -1;21684 -1;23240 -1;25115 -1;30933 -1;25118 -2;30935 -2;34770 -2;37917 -2;34774 -1;37923 -1;43656 -1;43679 -1;23589 -1;43833 -1;32460 -1;43918 -1;32462 -2;43919 -2;38654 -2;44030 -2;38660 -1;44032 -1;44105 -1;44147 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12017 B14016.46;21684 B14016.79;23240 B14016.48;25115 B14016.80;30933 B14016.50;25118 B14016.81;30935 B14016.52;34770 B14016.82;37917 B14016.54;25118 B14016.83;30935 B14016.56;34770 B14016.84;37917 B14016.58;34774 B14016.85;37923 B14016.60;43656 B14016.86;43679 B14016.62;23589 B14016.87;43833 B14016.64;32460 B14016.88;43918 B14016.66;32462 B14016.89;43919 B14016.68;38654 B14016.90;44030 B14016.70;32462 B14016.91;43919 B14016.72;38654 B14016.92;44030 B14016.74;38660 B14016.93;44032 B14016.76;44105 B14016.137;44147 B14016.78"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-146321) 67108864, degreeTerms% "12013 1;12016 -1;21966 -1;23268 -1;25115 -1;30933 -1;28103 -2;30998 -2;34770 -2;37917 -2;37862 -1;38020 -1;43656 -1;43679 -1;31640 -1;43858 -1;32460 -1;43918 -1;38388 -2;43969 -2;38654 -2;44030 -2;44049 -1;44083 -1;44105 -1;44147 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12016 B14016.46;21966 B14016.96;23268 B14016.49;25115 B14016.80;30933 B14016.50;28103 B14016.97;30998 B14016.53;34770 B14016.82;37917 B14016.54;28103 B14016.98;30998 B14016.57;34770 B14016.84;37917 B14016.58;37862 B14016.99;38020 B14016.61;43656 B14016.86;43679 B14016.62;31640 B14016.117;43858 B14016.115;32460 B14016.88;43918 B14016.66;38388 B14016.101;43969 B14016.69;38654 B14016.90;44030 B14016.70;38388 B14016.102;43969 B14016.73;38654 B14016.92;44030 B14016.74;44049 B14016.138;44083 B14016.77;44105 B14016.137;44147 B14016.78"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-156247) 67108864, degreeTerms% "12013 1;12015 -1;21972 -1;23272 -1;25118 -1;30935 -1;28103 -1;30998 -1;34770 -1;37917 -1;28119 -1;31010 -1;34774 -1;37923 -1;37862 -1;38020 -1;43656 -1;43679 -1;31645 -1;43861 -1;32462 -1;43919 -1;38388 -1;43969 -1;38654 -1;44030 -1;38394 -1;43971 -1;38660 -1;44032 -1;44049 -1;44083 -1;44105 -1;44147 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12015 B14016.131;21972 B14016.118;23272 B14016.51;25118 B14016.81;30935 B14016.52;28103 B14016.97;30998 B14016.53;34770 B14016.82;37917 B14016.54;28119 B14016.105;31010 B14016.59;34774 B14016.85;37923 B14016.60;37862 B14016.99;38020 B14016.61;43656 B14016.86;43679 B14016.62;31645 B14016.139;43861 B14016.116;32462 B14016.89;43919 B14016.68;38388 B14016.101;43969 B14016.69;38654 B14016.90;44030 B14016.70;38394 B14016.107;43971 B14016.75;38660 B14016.93;44032 B14016.76;44049 B14016.138;44083 B14016.77;44105 B14016.137;44147 B14016.78"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-156247) 67108864, degreeTerms% "12013 1;12015 -1;21972 -1;23272 -1;25118 -1;30935 -1;28103 -1;30998 -1;34770 -1;37917 -1;28119 -1;31010 -1;34774 -1;37923 -1;37862 -1;38020 -1;43656 -1;43679 -1;31645 -1;43861 -1;32462 -1;43919 -1;38388 -1;43969 -1;38654 -1;44030 -1;38394 -1;43971 -1;38660 -1;44032 -1;44049 -1;44083 -1;44105 -1;44147 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-670895) 33554432, degreeTerms% "12013 1;12014 -1;23216 -1;43748 -1;23589 -1;43833 -1;31640 -1;43858 -1;32460 -1;43918 -1;31645 -2;43861 -2;32462 -2;43919 -2;38388 -2;43969 -2;38654 -2;44030 -2;38394 -1;43971 -1;38660 -1;44032 -1;44049 -1;44083 -1;44105 -1;44147 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12014 B14016.46;23216 B14016.108;43748 B14016.63;23589 B14016.87;43833 B14016.64;31640 B14016.117;43858 B14016.115;32460 B14016.88;43918 B14016.66;31645 B14016.139;43861 B14016.116;32462 B14016.89;43919 B14016.68;38388 B14016.101;43969 B14016.69;38654 B14016.90;44030 B14016.70;31645 B14016.142;43861 B14016.136;32462 B14016.91;43919 B14016.72;38388 B14016.102;43969 B14016.73;38654 B14016.92;44030 B14016.74;38394 B14016.107;43971 B14016.75;38660 B14016.93;44032 B14016.76;44049 B14016.138;44083 B14016.77;44105 B14016.137;44147 B14016.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03465 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-413737) 67108864, degreeTerms% "03465 1;03466 -1;12024 -1;13143 -1;13323 -1;14555 -1;13970 -2;14958 -2;15071 -2;15361 -2;15486 -1;15610 -1;15678 -1;15780 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03466 B14016.2;12024 B14016.143;13143 B14016.144;13323 B14016.145;14555 B14016.146;13970 B14016.147;14958 B14016.148;15071 B14016.149;15361 B14016.150;13970 B14016.151;14958 B14016.152;15071 B14016.153;15361 B14016.154;15486 B14016.155;15610 B14016.156;15678 B14016.157;15780 B14016.158"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03465 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-351673) 33554432, degreeTerms% "03465 1;03476 -1;06912 -1;13143 -1;08199 -1;14555 -1;10827 -2;14958 -2;11733 -2;15361 -2;14210 -1;15610 -1;14467 -1;15780 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03476 B14016.2;06912 B14016.159;08199 B14016.160;10827 B14016.161;11733 B14016.162;10827 B14016.163;11733 B14016.164;14210 B14016.165;14467 B14016.166;13143 B14016.144;14555 B14016.146;14958 B14016.148;15361 B14016.150;14958 B14016.152;15361 B14016.154;15610 B14016.156;15780 B14016.158"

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

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03465 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-102599) 67108864, degreeTerms% "03465 1;03472 -1;06995 -1;13323 -1;08199 -1;14555 -1;10918 -2;15071 -2;11733 -2;15361 -2;14283 -1;15678 -1;14467 -1;15780 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03472 B14016.2;06995 B14016.167;08199 B14016.160;10918 B14016.168;11733 B14016.162;10918 B14016.169;11733 B14016.164;14283 B14016.170;14467 B14016.166;13323 B14016.145;14555 B14016.146;15071 B14016.149;15361 B14016.150;15071 B14016.153;15361 B14016.154;15678 B14016.157;15780 B14016.158"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03465 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-61441) 67108864, degreeTerms% "03465 1;03468 -1;09077 -1;13970 -1;10827 -1;14958 -1;10918 -1;15071 -1;11733 -1;15361 -1;13444 -1;15486 -1;14210 -1;15610 -1;14283 -1;15678 -1;14467 -1;15780 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03468 B14016.171;09077 B14016.172;10827 B14016.161;10918 B14016.168;11733 B14016.162;13444 B14016.173;14210 B14016.165;14283 B14016.170;14467 B14016.166;13970 B14016.147;14958 B14016.148;15071 B14016.149;15361 B14016.150;15486 B14016.155;15610 B14016.156;15678 B14016.157;15780 B14016.158"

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-61441) 67108864, degreeTerms% "03465 1;03468 -1;09077 -1;13970 -1;10827 -1;14958 -1;10918 -1;15071 -1;11733 -1;15361 -1;13444 -1;15486 -1;14210 -1;15610 -1;14283 -1;15678 -1;14467 -1;15780 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-394249) 67108864, degreeTerms% "12019 1;12024 -1;21572 -1;23280 -1;23289 -1;30939 -1;23328 -2;31017 -2;31029 -2;37924 -2;31150 -1;38027 -1;38034 -1;43680 -1;43756 -1;43873 -1;43882 -1;44154 -1;43930 -2;44186 -2;44198 -2;44267 -2;44319 -1;44441 -1;44448 -1;44553 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12024 B14016.174;21572 B14016.175;23280 B14016.176;23289 B14016.177;30939 B14016.178;23328 B14016.179;31017 B14016.180;31029 B14016.181;37924 B14016.182;23328 B14016.183;31017 B14016.184;31029 B14016.185;37924 B14016.186;31150 B14016.187;38027 B14016.188;38034 B14016.189;43680 B14016.190;43756 B14016.191;43873 B14016.192;43882 B14016.193;44154 B14016.194;43930 B14016.195;44186 B14016.196;44198 B14016.197;44267 B14016.198;43930 B14016.199;44186 B14016.200;44198 B14016.201;44267 B14016.202;44319 B14016.203;44441 B14016.204;44448 B14016.205;44553 B14016.206"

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

end EN.Certificate.ReplayDegreeRows.Rows14080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14096

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1654551) 67108864, degreeTerms% "12019 1;12023 -1;21989 -1;23280 -1;25339 -1;30939 -1;28201 -2;31017 -2;35177 -2;37924 -2;37873 -1;38027 -1;43658 -1;43680 -1;32437 -1;43873 -1;35487 -1;44154 -1;40923 -2;44186 -2;41522 -2;44267 -2;44369 -1;44441 -1;44498 -1;44553 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12023 B14016.174;21989 B14016.207;23280 B14016.176;25339 B14016.208;30939 B14016.178;28201 B14016.209;31017 B14016.180;35177 B14016.210;37924 B14016.182;28201 B14016.211;31017 B14016.184;35177 B14016.212;37924 B14016.186;37873 B14016.213;38027 B14016.188;43658 B14016.214;43680 B14016.190;32437 B14016.215;43873 B14016.192;35487 B14016.216;44154 B14016.194;40923 B14016.217;44186 B14016.196;41522 B14016.218;44267 B14016.198;40923 B14016.219;44186 B14016.200;41522 B14016.220;44267 B14016.202;44369 B14016.221;44441 B14016.204;44498 B14016.222;44553 B14016.206"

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

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-10845) 67108864, degreeTerms% "12019 1;12022 -1;22017 -1;23289 -1;25339 -1;30939 -1;28250 -2;31029 -2;35177 -2;37924 -2;37882 -1;38034 -1;43658 -1;43680 -1;32463 -1;43882 -1;35487 -1;44154 -1;40942 -2;44198 -2;41522 -2;44267 -2;44376 -1;44448 -1;44498 -1;44553 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12022 B14016.174;22017 B14016.223;23289 B14016.177;25339 B14016.208;30939 B14016.178;28250 B14016.224;31029 B14016.181;35177 B14016.210;37924 B14016.182;28250 B14016.225;31029 B14016.185;35177 B14016.212;37924 B14016.186;37882 B14016.226;38034 B14016.189;43658 B14016.214;43680 B14016.190;32463 B14016.227;43882 B14016.193;35487 B14016.216;44154 B14016.194;40942 B14016.228;44198 B14016.197;41522 B14016.218;44267 B14016.198;40942 B14016.229;44198 B14016.201;41522 B14016.220;44267 B14016.202;44376 B14016.230;44448 B14016.205;44498 B14016.222;44553 B14016.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-432285) 67108864, degreeTerms% "12019 1;12021 -1;22599 -1;23328 -1;28201 -1;31017 -1;28250 -1;31029 -1;35177 -1;37924 -1;30748 -1;31150 -1;37873 -1;38027 -1;37882 -1;38034 -1;43658 -1;43680 -1;38389 -1;43930 -1;40923 -1;44186 -1;40942 -1;44198 -1;41522 -1;44267 -1;44294 -1;44319 -1;44369 -1;44441 -1;44376 -1;44448 -1;44498 -1;44553 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12021 B14016.231;22599 B14016.232;23328 B14016.179;28201 B14016.209;31017 B14016.180;28250 B14016.224;31029 B14016.181;35177 B14016.210;37924 B14016.182;30748 B14016.233;31150 B14016.187;37873 B14016.213;38027 B14016.188;37882 B14016.226;38034 B14016.189;43658 B14016.214;43680 B14016.190;38389 B14016.234;43930 B14016.195;40923 B14016.217;44186 B14016.196;40942 B14016.228;44198 B14016.197;41522 B14016.218;44267 B14016.198;44294 B14016.235;44319 B14016.203;44369 B14016.221;44441 B14016.204;44376 B14016.230;44448 B14016.205;44498 B14016.222;44553 B14016.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-432285) 67108864, degreeTerms% "12019 1;12021 -1;22599 -1;23328 -1;28201 -1;31017 -1;28250 -1;31029 -1;35177 -1;37924 -1;30748 -1;31150 -1;37873 -1;38027 -1;37882 -1;38034 -1;43658 -1;43680 -1;38389 -1;43930 -1;40923 -1;44186 -1;40942 -1;44198 -1;41522 -1;44267 -1;44294 -1;44319 -1;44369 -1;44441 -1;44376 -1;44448 -1;44498 -1;44553 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-848249) 67108864, degreeTerms% "12019 1;12020 -1;30887 -1;43756 -1;32437 -1;43873 -1;32463 -1;43882 -1;35487 -1;44154 -1;38389 -2;43930 -2;40923 -2;44186 -2;40942 -2;44198 -2;41522 -2;44267 -2;44294 -1;44319 -1;44369 -1;44441 -1;44376 -1;44448 -1;44498 -1;44553 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12020 B14016.174;30887 B14016.236;43756 B14016.191;32437 B14016.215;43873 B14016.192;32463 B14016.227;43882 B14016.193;35487 B14016.216;44154 B14016.194;38389 B14016.234;43930 B14016.195;40923 B14016.217;44186 B14016.196;40942 B14016.228;44198 B14016.197;41522 B14016.218;44267 B14016.198;38389 B14016.237;43930 B14016.199;40923 B14016.219;44186 B14016.200;40942 B14016.229;44198 B14016.201;41522 B14016.220;44267 B14016.202;44294 B14016.235;44319 B14016.203;44369 B14016.221;44441 B14016.204;44376 B14016.230;44448 B14016.205;44498 B14016.222;44553 B14016.206"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03481 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-122201) 33554432, degreeTerms% "03481 1;03482 -1;12029 -1;13168 -2;14571 -1;13976 -2;14998 -4;15373 -2;15492 -1;15622 -2;15785 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03482 B14016.2;12029 B14016.143;13168 B14016.144;13168 B14016.145;14571 B14016.146;13976 B14016.147;14998 B14016.148;14998 B14016.238;15373 B14016.150;13976 B14016.151;14998 B14016.152;14998 B14016.239;15373 B14016.154;15492 B14016.155;15622 B14016.156;15622 B14016.157;15785 B14016.158"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03481 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-745003) 67108864, degreeTerms% "03481 1;03488 -1;06931 -1;13168 -1;08210 -1;14571 -1;10867 -2;14998 -2;11739 -2;15373 -2;14223 -1;15622 -1;14472 -1;15785 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03488 B14016.240;06931 B14016.159;08210 B14016.160;10867 B14016.161;11739 B14016.162;10867 B14016.163;11739 B14016.164;14223 B14016.165;14472 B14016.166;13168 B14016.144;14571 B14016.146;14998 B14016.148;15373 B14016.150;14998 B14016.152;15373 B14016.154;15622 B14016.156;15785 B14016.158"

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

noncomputable def row7 : WeightedRow := ⟨mkRat (-745003) 67108864, degreeTerms% "03481 1;03488 -1;06931 -1;13168 -1;08210 -1;14571 -1;10867 -2;14998 -2;11739 -2;15373 -2;14223 -1;15622 -1;14472 -1;15785 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03481 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-751521) 33554432, degreeTerms% "03481 1;03484 -1;09084 -1;13976 -1;10867 -2;14998 -2;11739 -1;15373 -1;13450 -1;15492 -1;14223 -2;15622 -2;14472 -1;15785 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03484 B14016.171;09084 B14016.172;10867 B14016.161;10867 B14016.241;11739 B14016.162;13450 B14016.173;14223 B14016.165;14223 B14016.170;14472 B14016.166;13976 B14016.147;14998 B14016.148;14998 B14016.238;15373 B14016.150;15492 B14016.155;15622 B14016.156;15622 B14016.157;15785 B14016.158"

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-751521) 33554432, degreeTerms% "03481 1;03484 -1;09084 -1;13976 -1;10867 -2;14998 -2;11739 -1;15373 -1;13450 -1;15492 -1;14223 -2;15622 -2;14472 -1;15785 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12025 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-124403) 67108864, degreeTerms% "12025 1;12029 -1;21573 -1;23281 -2;30940 -1;23329 -2;31018 -4;37925 -2;31151 -1;38028 -2;43681 -1;43757 -1;43874 -2;44155 -1;43931 -2;44187 -4;44268 -2;44320 -1;44442 -2;44554 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12029 B14016.174;21573 B14016.175;23281 B14016.176;23281 B14016.177;30940 B14016.178;23329 B14016.179;31018 B14016.180;31018 B14016.181;37925 B14016.182;23329 B14016.183;31018 B14016.184;31018 B14016.185;37925 B14016.186;31151 B14016.187;38028 B14016.188;38028 B14016.189;43681 B14016.190;43757 B14016.191;43874 B14016.192;43874 B14016.193;44155 B14016.194;43931 B14016.195;44187 B14016.196;44187 B14016.197;44268 B14016.198;43931 B14016.199;44187 B14016.200;44187 B14016.201;44268 B14016.202;44320 B14016.203;44442 B14016.204;44442 B14016.205;44554 B14016.206"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12025 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-281683) 33554432, degreeTerms% "12025 1;12028 -1;21993 -1;23281 -1;25342 -1;30940 -1;28208 -2;31018 -2;35179 -2;37925 -2;37874 -1;38028 -1;43659 -1;43681 -1;32442 -1;43874 -1;35489 -1;44155 -1;40929 -2;44187 -2;41524 -2;44268 -2;44370 -1;44442 -1;44499 -1;44554 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12028 B14016.242;21993 B14016.207;23281 B14016.176;25342 B14016.208;30940 B14016.178;28208 B14016.209;31018 B14016.180;35179 B14016.210;37925 B14016.182;28208 B14016.211;31018 B14016.184;35179 B14016.212;37925 B14016.186;37874 B14016.213;38028 B14016.188;43659 B14016.214;43681 B14016.190;32442 B14016.215;43874 B14016.192;35489 B14016.216;44155 B14016.194;40929 B14016.217;44187 B14016.196;41524 B14016.218;44268 B14016.198;40929 B14016.219;44187 B14016.200;41524 B14016.220;44268 B14016.202;44370 B14016.221;44442 B14016.204;44499 B14016.222;44554 B14016.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-281683) 33554432, degreeTerms% "12025 1;12028 -1;21993 -1;23281 -1;25342 -1;30940 -1;28208 -2;31018 -2;35179 -2;37925 -2;37874 -1;38028 -1;43659 -1;43681 -1;32442 -1;43874 -1;35489 -1;44155 -1;40929 -2;44187 -2;41524 -2;44268 -2;44370 -1;44442 -1;44499 -1;44554 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12025 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-271105) 67108864, degreeTerms% "12025 1;12027 -1;22600 -1;23329 -1;28208 -2;31018 -2;35179 -1;37925 -1;30749 -1;31151 -1;37874 -2;38028 -2;43659 -1;43681 -1;38391 -1;43931 -1;40929 -2;44187 -2;41524 -1;44268 -1;44295 -1;44320 -1;44370 -2;44442 -2;44499 -1;44554 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12027 B14016.231;22600 B14016.232;23329 B14016.179;28208 B14016.209;31018 B14016.180;28208 B14016.224;31018 B14016.181;35179 B14016.210;37925 B14016.182;30749 B14016.233;31151 B14016.187;37874 B14016.213;38028 B14016.188;37874 B14016.226;38028 B14016.189;43659 B14016.214;43681 B14016.190;38391 B14016.234;43931 B14016.195;40929 B14016.217;44187 B14016.196;40929 B14016.243;44187 B14016.197;41524 B14016.218;44268 B14016.198;44295 B14016.235;44320 B14016.203;44370 B14016.221;44442 B14016.204;44370 B14016.230;44442 B14016.205;44499 B14016.222;44554 B14016.206"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-271105) 67108864, degreeTerms% "12025 1;12027 -1;22600 -1;23329 -1;28208 -2;31018 -2;35179 -1;37925 -1;30749 -1;31151 -1;37874 -2;38028 -2;43659 -1;43681 -1;38391 -1;43931 -1;40929 -2;44187 -2;41524 -1;44268 -1;44295 -1;44320 -1;44370 -2;44442 -2;44499 -1;44554 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12025 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3999809) 67108864, degreeTerms% "12025 1;12026 -1;30888 -1;43757 -1;32442 -2;43874 -2;35489 -1;44155 -1;38391 -2;43931 -2;40929 -4;44187 -4;41524 -2;44268 -2;44295 -1;44320 -1;44370 -2;44442 -2;44499 -1;44554 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12026 B14016.174;30888 B14016.236;43757 B14016.191;32442 B14016.215;43874 B14016.192;32442 B14016.227;43874 B14016.193;35489 B14016.216;44155 B14016.194;38391 B14016.234;43931 B14016.195;40929 B14016.217;44187 B14016.196;40929 B14016.243;44187 B14016.197;41524 B14016.218;44268 B14016.198;38391 B14016.237;43931 B14016.199;40929 B14016.219;44187 B14016.200;40929 B14016.244;44187 B14016.201;41524 B14016.220;44268 B14016.202;44295 B14016.235;44320 B14016.203;44370 B14016.221;44442 B14016.204;44370 B14016.230;44442 B14016.205;44499 B14016.222;44554 B14016.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14096
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14112

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1053) 8388608, degreeTerms% "12030 1;12035 -1;21574 -1;23283 -1;23291 -1;30942 -1;23331 -2;31020 -2;31031 -2;37927 -2;31153 -1;38029 -1;38036 -1;43682 -1;43750 -1;43875 -1;43883 -1;44156 -1;43932 -2;44188 -2;44199 -2;44269 -2;44321 -1;44443 -1;44449 -1;44555 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12035 B14016.174;21574 B14016.175;23283 B14016.176;23291 B14016.177;30942 B14016.178;23331 B14016.179;31020 B14016.180;31031 B14016.181;37927 B14016.182;23331 B14016.183;31020 B14016.184;31031 B14016.185;37927 B14016.186;31153 B14016.187;38029 B14016.188;38036 B14016.189;43682 B14016.190;43750 B14016.191;43875 B14016.192;43883 B14016.193;44156 B14016.194;43932 B14016.195;44188 B14016.196;44199 B14016.197;44269 B14016.198;43932 B14016.199;44188 B14016.200;44199 B14016.201;44269 B14016.202;44321 B14016.203;44443 B14016.204;44449 B14016.205;44555 B14016.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-622685) 33554432, degreeTerms% "12030 1;12034 -1;21994 -1;23283 -1;25345 -1;30942 -1;28209 -2;31020 -2;35182 -2;37927 -2;37875 -1;38029 -1;43660 -1;43682 -1;32439 -1;43875 -1;35491 -1;44156 -1;40931 -2;44188 -2;41529 -2;44269 -2;44371 -1;44443 -1;44500 -1;44555 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12034 B14016.174;21994 B14016.207;23283 B14016.176;25345 B14016.208;30942 B14016.178;28209 B14016.209;31020 B14016.180;35182 B14016.210;37927 B14016.182;28209 B14016.211;31020 B14016.184;35182 B14016.212;37927 B14016.186;37875 B14016.213;38029 B14016.188;43660 B14016.214;43682 B14016.190;32439 B14016.215;43875 B14016.192;35491 B14016.216;44156 B14016.194;40931 B14016.217;44188 B14016.196;41529 B14016.218;44269 B14016.198;40931 B14016.219;44188 B14016.200;41529 B14016.220;44269 B14016.202;44371 B14016.221;44443 B14016.204;44500 B14016.222;44555 B14016.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-122121) 4194304, degreeTerms% "12030 1;12033 -1;22018 -1;23291 -1;25345 -1;30942 -1;28251 -2;31031 -2;35182 -2;37927 -2;37883 -1;38036 -1;43660 -1;43682 -1;32453 -1;43883 -1;35491 -1;44156 -1;40947 -2;44199 -2;41529 -2;44269 -2;44377 -1;44449 -1;44500 -1;44555 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12033 B14016.174;22018 B14016.223;23291 B14016.177;25345 B14016.208;30942 B14016.178;28251 B14016.224;31031 B14016.181;35182 B14016.210;37927 B14016.182;28251 B14016.225;31031 B14016.185;35182 B14016.212;37927 B14016.186;37883 B14016.226;38036 B14016.189;43660 B14016.214;43682 B14016.190;32453 B14016.227;43883 B14016.193;35491 B14016.216;44156 B14016.194;40947 B14016.228;44199 B14016.197;41529 B14016.218;44269 B14016.198;40947 B14016.229;44199 B14016.201;41529 B14016.220;44269 B14016.202;44377 B14016.230;44449 B14016.205;44500 B14016.222;44555 B14016.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-550259) 67108864, degreeTerms% "12030 1;12032 -1;22601 -1;23331 -1;28209 -1;31020 -1;28251 -1;31031 -1;35182 -1;37927 -1;30750 -1;31153 -1;37875 -1;38029 -1;37883 -1;38036 -1;43660 -1;43682 -1;38380 -1;43932 -1;40931 -1;44188 -1;40947 -1;44199 -1;41529 -1;44269 -1;44296 -1;44321 -1;44371 -1;44443 -1;44377 -1;44449 -1;44500 -1;44555 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12032 B14016.231;22601 B14016.232;23331 B14016.179;28209 B14016.209;31020 B14016.180;28251 B14016.224;31031 B14016.181;35182 B14016.210;37927 B14016.182;30750 B14016.233;31153 B14016.187;37875 B14016.213;38029 B14016.188;37883 B14016.226;38036 B14016.189;43660 B14016.214;43682 B14016.190;38380 B14016.234;43932 B14016.195;40931 B14016.217;44188 B14016.196;40947 B14016.228;44199 B14016.197;41529 B14016.218;44269 B14016.198;44296 B14016.235;44321 B14016.203;44371 B14016.221;44443 B14016.204;44377 B14016.230;44449 B14016.205;44500 B14016.222;44555 B14016.206"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-550259) 67108864, degreeTerms% "12030 1;12032 -1;22601 -1;23331 -1;28209 -1;31020 -1;28251 -1;31031 -1;35182 -1;37927 -1;30750 -1;31153 -1;37875 -1;38029 -1;37883 -1;38036 -1;43660 -1;43682 -1;38380 -1;43932 -1;40931 -1;44188 -1;40947 -1;44199 -1;41529 -1;44269 -1;44296 -1;44321 -1;44371 -1;44443 -1;44377 -1;44449 -1;44500 -1;44555 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1536169) 33554432, degreeTerms% "12030 1;12031 -1;30869 -1;43750 -1;32439 -1;43875 -1;32453 -1;43883 -1;35491 -1;44156 -1;38380 -2;43932 -2;40931 -2;44188 -2;40947 -2;44199 -2;41529 -2;44269 -2;44296 -1;44321 -1;44371 -1;44443 -1;44377 -1;44449 -1;44500 -1;44555 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12031 B14016.174;30869 B14016.236;43750 B14016.191;32439 B14016.215;43875 B14016.192;32453 B14016.227;43883 B14016.193;35491 B14016.216;44156 B14016.194;38380 B14016.234;43932 B14016.195;40931 B14016.217;44188 B14016.196;40947 B14016.228;44199 B14016.197;41529 B14016.218;44269 B14016.198;38380 B14016.237;43932 B14016.199;40931 B14016.219;44188 B14016.200;40947 B14016.229;44199 B14016.201;41529 B14016.220;44269 B14016.202;44296 B14016.235;44321 B14016.203;44371 B14016.221;44443 B14016.204;44377 B14016.230;44449 B14016.205;44500 B14016.222;44555 B14016.206"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03308 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-398877) 67108864, degreeTerms% "03308 1;03309 -1;12041 -1;13149 -1;13212 -1;14545 -1;13990 -2;14901 -2;14922 -2;15273 -2;15435 -1;15528 -1;15541 -1;15717 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03309 B14016.2;12041 B14016.143;13149 B14016.144;13212 B14016.145;14545 B14016.146;13990 B14016.147;14901 B14016.245;14922 B14016.149;15273 B14016.150;13990 B14016.151;14901 B14016.246;14922 B14016.153;15273 B14016.154;15435 B14016.155;15528 B14016.156;15541 B14016.157;15717 B14016.158"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03308 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-63815) 16777216, degreeTerms% "03308 1;03319 -1;06826 -1;13149 -1;08149 -1;14545 -1;10753 -2;14901 -2;11625 -2;15273 -2;14071 -1;15528 -1;14410 -1;15717 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03319 B14016.2;06826 B14016.159;08149 B14016.160;10753 B14016.247;11625 B14016.162;10753 B14016.248;11625 B14016.164;14071 B14016.165;14410 B14016.166;13149 B14016.144;14545 B14016.146;14901 B14016.245;15273 B14016.150;14901 B14016.246;15273 B14016.154;15528 B14016.156;15717 B14016.158"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03308 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-76569) 33554432, degreeTerms% "03308 1;03315 -1;06845 -1;13212 -1;08149 -1;14545 -1;10774 -2;14922 -2;11625 -2;15273 -2;14084 -1;15541 -1;14410 -1;15717 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03315 B14016.2;06845 B14016.167;08149 B14016.160;10774 B14016.168;11625 B14016.162;10774 B14016.169;11625 B14016.164;14084 B14016.170;14410 B14016.166;13212 B14016.145;14545 B14016.146;14922 B14016.149;15273 B14016.150;14922 B14016.153;15273 B14016.154;15541 B14016.157;15717 B14016.158"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03308 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-219009) 67108864, degreeTerms% "03308 1;03311 -1;09043 -1;13990 -1;10753 -1;14901 -1;10774 -1;14922 -1;11625 -1;15273 -1;13402 -1;15435 -1;14071 -1;15528 -1;14084 -1;15541 -1;14410 -1;15717 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03311 B14016.171;09043 B14016.172;10753 B14016.247;10774 B14016.168;11625 B14016.162;13402 B14016.173;14071 B14016.165;14084 B14016.170;14410 B14016.166;13990 B14016.147;14901 B14016.245;14922 B14016.149;15273 B14016.150;15435 B14016.155;15528 B14016.156;15541 B14016.157;15717 B14016.158"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-219009) 67108864, degreeTerms% "03308 1;03311 -1;09043 -1;13990 -1;10753 -1;14901 -1;10774 -1;14922 -1;11625 -1;15273 -1;13402 -1;15435 -1;14071 -1;15528 -1;14084 -1;15541 -1;14410 -1;15717 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3491) 8388608, degreeTerms% "12036 1;12041 -1;21575 -1;23284 -1;23292 -1;30943 -1;23336 -2;31022 -2;31033 -2;37928 -2;31158 -1;38031 -1;38038 -1;43683 -1;43759 -1;43878 -1;43886 -1;44160 -1;43938 -2;44193 -2;44203 -2;44270 -2;44327 -1;44444 -1;44450 -1;44556 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12041 B14016.174;21575 B14016.175;23284 B14016.176;23292 B14016.177;30943 B14016.178;23336 B14016.179;31022 B14016.180;31033 B14016.181;37928 B14016.182;23336 B14016.183;31022 B14016.184;31033 B14016.185;37928 B14016.186;31158 B14016.187;38031 B14016.188;38038 B14016.189;43683 B14016.190;43759 B14016.191;43878 B14016.192;43886 B14016.193;44160 B14016.194;43938 B14016.195;44193 B14016.196;44203 B14016.197;44270 B14016.198;43938 B14016.199;44193 B14016.200;44203 B14016.201;44270 B14016.202;44327 B14016.203;44444 B14016.204;44450 B14016.205;44556 B14016.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-509913) 67108864, degreeTerms% "12036 1;12040 -1;21990 -1;23284 -1;25334 -1;30943 -1;28202 -2;31022 -2;35165 -2;37928 -2;37877 -1;38031 -1;43661 -1;43683 -1;32420 -1;43878 -1;35476 -1;44160 -1;40914 -2;44193 -2;41494 -2;44270 -2;44372 -1;44444 -1;44501 -1;44556 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12040 B14016.174;21990 B14016.207;23284 B14016.176;25334 B14016.208;30943 B14016.178;28202 B14016.209;31022 B14016.180;35165 B14016.210;37928 B14016.182;28202 B14016.211;31022 B14016.184;35165 B14016.212;37928 B14016.186;37877 B14016.213;38031 B14016.188;43661 B14016.214;43683 B14016.190;32420 B14016.215;43878 B14016.192;35476 B14016.216;44160 B14016.194;40914 B14016.249;44193 B14016.196;41494 B14016.218;44270 B14016.198;40914 B14016.250;44193 B14016.200;41494 B14016.220;44270 B14016.202;44372 B14016.221;44444 B14016.204;44501 B14016.222;44556 B14016.206"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-113181) 16777216, degreeTerms% "12036 1;12039 -1;22000 -1;23292 -1;25334 -1;30943 -1;28217 -2;31033 -2;35165 -2;37928 -2;37885 -1;38038 -1;43661 -1;43683 -1;32425 -1;43886 -1;35476 -1;44160 -1;40917 -2;44203 -2;41494 -2;44270 -2;44378 -1;44450 -1;44501 -1;44556 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12039 B14016.174;22000 B14016.223;23292 B14016.177;25334 B14016.208;30943 B14016.178;28217 B14016.224;31033 B14016.181;35165 B14016.210;37928 B14016.182;28217 B14016.225;31033 B14016.185;35165 B14016.212;37928 B14016.186;37885 B14016.226;38038 B14016.189;43661 B14016.214;43683 B14016.190;32425 B14016.227;43886 B14016.193;35476 B14016.216;44160 B14016.194;40917 B14016.228;44203 B14016.197;41494 B14016.218;44270 B14016.198;40917 B14016.229;44203 B14016.201;41494 B14016.220;44270 B14016.202;44378 B14016.230;44450 B14016.205;44501 B14016.222;44556 B14016.206"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-120527) 67108864, degreeTerms% "12036 1;12038 -1;22602 -1;23336 -1;28202 -1;31022 -1;28217 -1;31033 -1;35165 -1;37928 -1;30755 -1;31158 -1;37877 -1;38031 -1;37885 -1;38038 -1;43661 -1;43683 -1;38387 -1;43938 -1;40914 -1;44193 -1;40917 -1;44203 -1;41494 -1;44270 -1;44302 -1;44327 -1;44372 -1;44444 -1;44378 -1;44450 -1;44501 -1;44556 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12038 B14016.231;22602 B14016.232;23336 B14016.179;28202 B14016.209;31022 B14016.180;28217 B14016.224;31033 B14016.181;35165 B14016.210;37928 B14016.182;30755 B14016.233;31158 B14016.187;37877 B14016.213;38031 B14016.188;37885 B14016.226;38038 B14016.189;43661 B14016.214;43683 B14016.190;38387 B14016.234;43938 B14016.195;40914 B14016.249;44193 B14016.196;40917 B14016.228;44203 B14016.197;41494 B14016.218;44270 B14016.198;44302 B14016.235;44327 B14016.203;44372 B14016.221;44444 B14016.204;44378 B14016.230;44450 B14016.205;44501 B14016.222;44556 B14016.206"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-120527) 67108864, degreeTerms% "12036 1;12038 -1;22602 -1;23336 -1;28202 -1;31022 -1;28217 -1;31033 -1;35165 -1;37928 -1;30755 -1;31158 -1;37877 -1;38031 -1;37885 -1;38038 -1;43661 -1;43683 -1;38387 -1;43938 -1;40914 -1;44193 -1;40917 -1;44203 -1;41494 -1;44270 -1;44302 -1;44327 -1;44372 -1;44444 -1;44378 -1;44450 -1;44501 -1;44556 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows14112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-152509) 67108864, degreeTerms% "12036 1;12037 -1;30878 -1;43759 -1;32420 -1;43878 -1;32425 -1;43886 -1;35476 -1;44160 -1;38387 -2;43938 -2;40914 -2;44193 -2;40917 -2;44203 -2;41494 -2;44270 -2;44302 -1;44327 -1;44372 -1;44444 -1;44378 -1;44450 -1;44501 -1;44556 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12037 B14016.174;30878 B14016.236;43759 B14016.191;32420 B14016.215;43878 B14016.192;32425 B14016.227;43886 B14016.193;35476 B14016.216;44160 B14016.194;38387 B14016.234;43938 B14016.195;40914 B14016.249;44193 B14016.196;40917 B14016.228;44203 B14016.197;41494 B14016.218;44270 B14016.198;38387 B14016.237;43938 B14016.199;40914 B14016.250;44193 B14016.200;40917 B14016.229;44203 B14016.201;41494 B14016.220;44270 B14016.202;44302 B14016.235;44327 B14016.203;44372 B14016.221;44444 B14016.204;44378 B14016.230;44450 B14016.205;44501 B14016.222;44556 B14016.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-284331) 16777216, degreeTerms% "03373 1;03374 -1;12048 -1;13156 -1;13336 -1;14560 -1;13858 -1;14895 -1;15052 -1;15302 -1;13997 -1;14970 -1;15078 -1;15367 -1;15465 -1;15577 -1;15646 -1;15750 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03374 B14016.2;12048 B14016.143;13156 B14016.144;13336 B14016.145;14560 B14016.251;13858 B14016.147;14895 B14016.148;15052 B14016.149;15302 B14016.150;13997 B14016.151;14970 B14016.152;15078 B14016.153;15367 B14016.252;15465 B14016.155;15577 B14016.156;15646 B14016.157;15750 B14016.158"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-322397) 67108864, degreeTerms% "03373 1;03388 -1;06870 -1;13156 -1;08170 -1;14560 -1;10747 -1;14895 -1;11650 -1;15302 -1;10801 -1;14970 -1;11694 -1;15367 -1;14123 -1;15577 -1;14432 -1;15750 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03388 B14016.2;06870 B14016.159;08170 B14016.160;10747 B14016.161;11650 B14016.162;10801 B14016.163;11694 B14016.164;14123 B14016.165;14432 B14016.166;13156 B14016.144;14560 B14016.251;14895 B14016.148;15302 B14016.150;14970 B14016.152;15367 B14016.252;15577 B14016.156;15750 B14016.158"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-404323) 33554432, degreeTerms% "03373 1;03383 -1;06981 -1;13336 -1;08170 -1;14560 -1;10885 -1;15052 -1;11650 -1;15302 -1;10899 -1;15078 -1;11694 -1;15367 -1;14255 -1;15646 -1;14432 -1;15750 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03383 B14016.2;06981 B14016.167;08170 B14016.160;10885 B14016.168;11650 B14016.162;10899 B14016.169;11694 B14016.164;14255 B14016.170;14432 B14016.166;13336 B14016.145;14560 B14016.251;15052 B14016.149;15302 B14016.150;15078 B14016.153;15367 B14016.252;15646 B14016.157;15750 B14016.158"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1217575) 67108864, degreeTerms% "03373 1;03379 -1;08951 -1;13858 -1;10747 -1;14895 -1;10885 -1;15052 -1;11650 -1;15302 -1;13427 -1;15465 -1;14123 -1;15577 -1;14255 -1;15646 -1;14432 -1;15750 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03379 B14016.2;08951 B14016.172;10747 B14016.161;10885 B14016.168;11650 B14016.162;13427 B14016.173;14123 B14016.165;14255 B14016.170;14432 B14016.166;13858 B14016.147;14895 B14016.148;15052 B14016.149;15302 B14016.150;15465 B14016.155;15577 B14016.156;15646 B14016.157;15750 B14016.158"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-731059) 67108864, degreeTerms% "03373 1;03376 -1;09057 -1;13997 -1;10801 -1;14970 -1;10899 -1;15078 -1;11694 -1;15367 -1;13427 -1;15465 -1;14123 -1;15577 -1;14255 -1;15646 -1;14432 -1;15750 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03376 B14016.2;09057 B14016.253;10801 B14016.163;10899 B14016.169;11694 B14016.164;13427 B14016.173;14123 B14016.165;14255 B14016.170;14432 B14016.166;13997 B14016.151;14970 B14016.152;15078 B14016.153;15367 B14016.252;15465 B14016.155;15577 B14016.156;15646 B14016.157;15750 B14016.158"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-795901) 33554432, degreeTerms% "12042 1;12048 -1;21576 -1;23285 -1;23295 -1;30944 -1;23332 -1;31021 -1;31036 -1;37929 -1;23337 -1;31023 -1;31039 -1;37931 -1;31155 -1;38030 -1;38041 -1;43684 -1;43760 -1;43879 -1;43888 -1;44161 -1;43935 -1;44192 -1;44205 -1;44271 -1;43939 -1;44194 -1;44207 -1;44272 -1;44325 -1;44445 -1;44452 -1;44557 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12048 B14016.174;21576 B14016.175;23285 B14016.176;23295 B14016.177;30944 B14016.178;23332 B14016.179;31021 B14016.180;31036 B14016.181;37929 B14016.182;23337 B14016.183;31023 B14016.184;31039 B14016.185;37931 B14016.186;31155 B14016.187;38030 B14016.188;38041 B14016.189;43684 B14016.190;43760 B14016.191;43879 B14016.192;43888 B14016.193;44161 B14016.194;43935 B14016.195;44192 B14016.196;44205 B14016.197;44271 B14016.198;43939 B14016.199;44194 B14016.200;44207 B14016.201;44272 B14016.202;44325 B14016.203;44445 B14016.204;44452 B14016.205;44557 B14016.206"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (51731) 67108864, degreeTerms% "12042 1;12047 -1;21991 -1;23285 -1;25340 -1;30944 -1;28191 -1;31021 -1;35170 -1;37929 -1;28203 -1;31023 -1;35178 -1;37931 -1;37876 -1;38030 -1;43662 -1;43684 -1;32429 -1;43879 -1;35481 -1;44161 -1;40913 -1;44192 -1;41502 -1;44271 -1;40925 -1;44194 -1;41523 -1;44272 -1;44373 -1;44445 -1;44502 -1;44557 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12047 B14016.174;21991 B14016.207;23285 B14016.176;25340 B14016.208;30944 B14016.178;28191 B14016.209;31021 B14016.180;35170 B14016.210;37929 B14016.182;28203 B14016.211;31023 B14016.184;35178 B14016.212;37931 B14016.186;37876 B14016.213;38030 B14016.188;43662 B14016.214;43684 B14016.190;32429 B14016.215;43879 B14016.192;35481 B14016.216;44161 B14016.194;40913 B14016.217;44192 B14016.196;41502 B14016.218;44271 B14016.198;40925 B14016.219;44194 B14016.200;41523 B14016.220;44272 B14016.202;44373 B14016.221;44445 B14016.204;44502 B14016.222;44557 B14016.206"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-164939) 16777216, degreeTerms% "12042 1;12046 -1;22019 -1;23295 -1;25340 -1;30944 -1;28238 -1;31036 -1;35170 -1;37929 -1;28252 -1;31039 -1;35178 -1;37931 -1;37888 -1;38041 -1;43662 -1;43684 -1;32461 -1;43888 -1;35481 -1;44161 -1;40939 -1;44205 -1;41502 -1;44271 -1;40943 -1;44207 -1;41523 -1;44272 -1;44380 -1;44452 -1;44502 -1;44557 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12046 B14016.174;22019 B14016.223;23295 B14016.177;25340 B14016.208;30944 B14016.178;28238 B14016.224;31036 B14016.181;35170 B14016.210;37929 B14016.182;28252 B14016.225;31039 B14016.185;35178 B14016.212;37931 B14016.186;37888 B14016.226;38041 B14016.189;43662 B14016.214;43684 B14016.190;32461 B14016.227;43888 B14016.193;35481 B14016.216;44161 B14016.194;40939 B14016.228;44205 B14016.197;41502 B14016.218;44271 B14016.198;40943 B14016.229;44207 B14016.201;41523 B14016.220;44272 B14016.202;44380 B14016.230;44452 B14016.205;44502 B14016.222;44557 B14016.206"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (233461) 67108864, degreeTerms% "12042 1;12045 -1;22582 -1;23332 -1;28191 -1;31021 -1;28238 -1;31036 -1;35170 -1;37929 -1;30752 -1;31155 -1;37876 -1;38030 -1;37888 -1;38041 -1;43662 -1;43684 -1;38360 -1;43935 -1;40913 -1;44192 -1;40939 -1;44205 -1;41502 -1;44271 -1;44300 -1;44325 -1;44373 -1;44445 -1;44380 -1;44452 -1;44502 -1;44557 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12045 B14016.174;22582 B14016.232;23332 B14016.179;28191 B14016.209;31021 B14016.180;28238 B14016.224;31036 B14016.181;35170 B14016.210;37929 B14016.182;30752 B14016.233;31155 B14016.187;37876 B14016.213;38030 B14016.188;37888 B14016.226;38041 B14016.189;43662 B14016.214;43684 B14016.190;38360 B14016.234;43935 B14016.195;40913 B14016.217;44192 B14016.196;40939 B14016.228;44205 B14016.197;41502 B14016.218;44271 B14016.198;44300 B14016.235;44325 B14016.203;44373 B14016.221;44445 B14016.204;44380 B14016.230;44452 B14016.205;44502 B14016.222;44557 B14016.206"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-772355) 33554432, degreeTerms% "12042 1;12044 -1;22603 -1;23337 -1;28203 -1;31023 -1;28252 -1;31039 -1;35178 -1;37931 -1;30752 -1;31155 -1;37876 -1;38030 -1;37888 -1;38041 -1;43662 -1;43684 -1;38390 -1;43939 -1;40925 -1;44194 -1;40943 -1;44207 -1;41523 -1;44272 -1;44300 -1;44325 -1;44373 -1;44445 -1;44380 -1;44452 -1;44502 -1;44557 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12044 B14016.174;22603 B14016.254;23337 B14016.183;28203 B14016.211;31023 B14016.184;28252 B14016.225;31039 B14016.185;35178 B14016.212;37931 B14016.186;30752 B14016.233;31155 B14016.187;37876 B14016.213;38030 B14016.188;37888 B14016.226;38041 B14016.189;43662 B14016.214;43684 B14016.190;38390 B14016.237;43939 B14016.199;40925 B14016.219;44194 B14016.200;40943 B14016.229;44207 B14016.201;41523 B14016.220;44272 B14016.202;44300 B14016.235;44325 B14016.203;44373 B14016.221;44445 B14016.204;44380 B14016.230;44452 B14016.205;44502 B14016.222;44557 B14016.206"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-9873) 16777216, degreeTerms% "12042 1;12043 -1;30882 -1;43760 -1;32429 -1;43879 -1;32461 -1;43888 -1;35481 -1;44161 -1;38360 -1;43935 -1;40913 -1;44192 -1;40939 -1;44205 -1;41502 -1;44271 -1;38390 -1;43939 -1;40925 -1;44194 -1;40943 -1;44207 -1;41523 -1;44272 -1;44300 -1;44325 -1;44373 -1;44445 -1;44380 -1;44452 -1;44502 -1;44557 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12043 B14016.174;30882 B14016.236;43760 B14016.191;32429 B14016.215;43879 B14016.192;32461 B14016.227;43888 B14016.193;35481 B14016.216;44161 B14016.194;38360 B14016.234;43935 B14016.195;40913 B14016.217;44192 B14016.196;40939 B14016.228;44205 B14016.197;41502 B14016.218;44271 B14016.198;38390 B14016.237;43939 B14016.199;40925 B14016.219;44194 B14016.200;40943 B14016.229;44207 B14016.201;41523 B14016.220;44272 B14016.202;44300 B14016.235;44325 B14016.203;44373 B14016.221;44445 B14016.204;44380 B14016.230;44452 B14016.205;44502 B14016.222;44557 B14016.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03423 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1675413) 33554432, degreeTerms% "03423 1;03424 -1;12055 -1;13181 -1;13258 -1;14575 -1;13865 -1;14977 -1;14937 -1;15326 -1;14004 -1;15005 -1;15028 -1;15378 -1;15475 -1;15615 -1;15597 -1;15767 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03424 B14016.2;12055 B14016.255;13258 B14016.144;13181 B14016.145;14575 B14016.251;13865 B14016.147;14937 B14016.148;14977 B14016.238;15326 B14016.150;14004 B14016.256;15028 B14016.246;15005 B14016.239;15378 B14016.252;15475 B14016.155;15597 B14016.156;15615 B14016.157;15767 B14016.158"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03423 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1482539) 16777216, degreeTerms% "03423 1;03433 -1;06924 -1;13181 -1;08186 -1;14575 -1;10839 -1;14977 -1;11668 -1;15326 -1;10860 -1;15005 -1;11712 -1;15378 -1;14216 -1;15615 -1;14448 -1;15767 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03433 B14016.2;06924 B14016.167;08186 B14016.160;10839 B14016.241;11668 B14016.162;10860 B14016.257;11712 B14016.164;14216 B14016.170;14448 B14016.166;13181 B14016.145;14575 B14016.251;14977 B14016.238;15326 B14016.150;15005 B14016.239;15378 B14016.252;15615 B14016.157;15767 B14016.158"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03423 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-334485) 67108864, degreeTerms% "03423 1;03438 -1;06898 -1;13258 -1;08186 -1;14575 -1;10789 -1;14937 -1;11668 -1;15326 -1;10819 -1;15028 -1;11712 -1;15378 -1;14144 -1;15597 -1;14448 -1;15767 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03438 B14016.2;06898 B14016.159;08186 B14016.160;10789 B14016.161;11668 B14016.162;10819 B14016.248;11712 B14016.164;14144 B14016.165;14448 B14016.166;13258 B14016.144;14575 B14016.251;14937 B14016.148;15326 B14016.150;15028 B14016.246;15378 B14016.252;15597 B14016.156;15767 B14016.158"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03423 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-460577) 16777216, degreeTerms% "03423 1;03429 -1;08965 -1;13865 -1;10839 -1;14977 -1;10789 -1;14937 -1;11668 -1;15326 -1;13437 -1;15475 -1;14216 -1;15615 -1;14144 -1;15597 -1;14448 -1;15767 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03429 B14016.2;08965 B14016.172;10789 B14016.161;10839 B14016.241;11668 B14016.162;13437 B14016.173;14144 B14016.165;14216 B14016.170;14448 B14016.166;13865 B14016.147;14937 B14016.148;14977 B14016.238;15326 B14016.150;15475 B14016.155;15597 B14016.156;15615 B14016.157;15767 B14016.158"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14128
end
