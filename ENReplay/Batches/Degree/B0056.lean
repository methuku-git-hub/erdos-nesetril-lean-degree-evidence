module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import ENReplay.DegreeTransfer.More
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R000
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayMaskMoves
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P005
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03584

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04602 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2953087) 33554432, degreeTerms% "04602 1;04604 -1;16474 -1;16630 -1;17802 -2;17882 -2;21580 -1;21601 -1;22336 -2;22375 -2;22975 -4;23041 -4;23340 -2;23391 -2;23785 -1;23819 -1;23973 -2;24006 -2;24046 -1;24091 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04604 P003.0967;16474 R000.0293;16630 R000.0241;17802 R000.0271;17882 R000.0242;17802 R000.0286;17882 R000.0243;21580 R000.0272;21601 R000.0244;22336 R000.0294;22375 R000.0249;22975 R000.0275;23041 R000.0250;22975 R000.0288;23041 R000.0251;23340 R000.0276;23391 R000.0252;22336 R000.0295;22375 R000.0257;22975 R000.0279;23041 R000.0258;22975 R000.0290;23041 R000.0259;23340 R000.0280;23391 R000.0260;23785 R000.0296;23819 R000.0265;23973 R000.0283;24006 R000.0266;23973 R000.0292;24006 R000.0267;24046 R000.0284;24091 R000.0268"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.More.x4_635_3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04602 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1104593) 67108864, degreeTerms% "04602 1;04603 -1;21645 -1;21711 -1;22244 -2;22299 -2;22820 -1;22862 -1;22336 -1;22375 -1;22975 -2;23041 -2;23340 -1;23391 -1;23534 -1;23561 -1;23705 -2;23753 -2;23923 -1;23947 -1;23785 -1;23819 -1;23973 -2;24006 -2;24046 -1;24091 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04603 R000.0297;21645 R000.0298;21711 R000.0245;22244 R000.0273;22299 R000.0246;22244 R000.0287;22299 R000.0247;22820 R000.0274;22862 R000.0248;22336 R000.0294;22375 R000.0249;22975 R000.0275;23041 R000.0250;22975 R000.0288;23041 R000.0251;23340 R000.0276;23391 R000.0252;23534 R000.0299;23561 R000.0261;23705 R000.0281;23753 R000.0262;23705 R000.0291;23753 R000.0263;23923 R000.0282;23947 R000.0264;23785 R000.0296;23819 R000.0265;23973 R000.0283;24006 R000.0266;23973 R000.0292;24006 R000.0267;24046 R000.0284;24091 R000.0268"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.More.x4_635_4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1104593) 67108864, degreeTerms% "04602 1;04603 -1;21645 -1;21711 -1;22244 -2;22299 -2;22820 -1;22862 -1;22336 -1;22375 -1;22975 -2;23041 -2;23340 -1;23391 -1;23534 -1;23561 -1;23705 -2;23753 -2;23923 -1;23947 -1;23785 -1;23819 -1;23973 -2;24006 -2;24046 -1;24091 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02176 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-117431) 33554432, degreeTerms% "02176 1;02180 -1;04612 -1;06563 -2;09013 -1;06765 -1;09290 -2;12191 -1;12364 -1;12636 -2;13414 -1;12959 -1;13794 -2;14292 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02180 P003.0966;04612 P003.0967;06563 P003.0968;06563 P003.0969;09013 P003.0970;06765 P003.0971;09290 P003.0972;09290 P003.0973;12191 P003.0974;12364 P003.0975;12636 P003.0976;12636 P003.1002;13414 P003.0978;12959 P003.0979;13794 P003.0980;13794 P003.0981;14292 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02176 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-63545) 16777216, degreeTerms% "02176 1;02179 -1;05295 -1;06563 -1;07495 -1;09013 -1;08781 -1;09290 -1;12071 -1;12191 -1;09844 -1;12636 -1;10992 -1;13414 -1;13591 -1;13794 -1;14016 -1;14292 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02179 P003.1001;05295 P003.0983;06563 P003.0968;07495 P003.0984;09013 P003.0970;08781 P003.0985;09290 P003.0972;12071 P003.0986;12191 P003.0974;09844 P003.0987;12636 P003.0976;10992 P003.0988;13414 P003.0978;13591 P003.0989;13794 P003.0980;14016 P003.0990;14292 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-63545) 16777216, degreeTerms% "02176 1;02179 -1;05295 -1;06563 -1;07495 -1;09013 -1;08781 -1;09290 -1;12071 -1;12191 -1;09844 -1;12636 -1;10992 -1;13414 -1;13591 -1;13794 -1;14016 -1;14292 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02176 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (44535) 67108864, degreeTerms% "02176 1;02178 -1;05879 -1;06765 -1;08781 -2;09290 -2;12071 -1;12191 -1;12817 -1;12959 -1;13591 -2;13794 -2;14016 -1;14292 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02178 P003.0966;05879 P003.0995;06765 P003.0971;08781 P003.0985;09290 P003.0972;08781 P003.0992;09290 P003.0973;12071 P003.0986;12191 P003.0974;12817 P003.0996;12959 P003.0979;13591 P003.0989;13794 P003.0980;13591 P003.0994;13794 P003.0981;14016 P003.0990;14292 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02176 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3002535) 67108864, degreeTerms% "02176 1;02177 -1;08553 -1;12364 -1;09844 -2;12636 -2;10992 -1;13414 -1;12817 -1;12959 -1;13591 -2;13794 -2;14016 -1;14292 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02177 P003.0966;08553 P003.0997;12364 P003.0975;09844 P003.0987;12636 P003.0976;09844 P003.0993;12636 P003.1002;10992 P003.0988;13414 P003.0978;12817 P003.0996;12959 P003.0979;13591 P003.0989;13794 P003.0980;13591 P003.0994;13794 P003.0981;14016 P003.0990;14292 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04607 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-13065) 67108864, degreeTerms% "04607 1;04612 -1;16160 -1;16602 -2;17839 -1;16633 -1;17884 -2;21602 -1;21713 -1;22302 -2;22865 -1;22379 -1;23046 -2;23395 -1;21724 -1;22308 -2;22870 -1;22384 -1;23053 -2;23401 -1;23564 -1;23757 -2;23950 -1;23824 -1;24010 -2;24092 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04612 P003.0967;16160 R000.0237;16602 R000.0238;16602 R000.0239;17839 R000.0240;16633 R000.0241;17884 R000.0242;17884 R000.0243;21602 R000.0244;21713 R000.0245;22302 R000.0246;22302 R000.0247;22865 R000.0248;22379 R000.0249;23046 R000.0250;23046 R000.0251;23395 R000.0252;21724 R000.0253;22308 R000.0254;22308 R000.0255;22870 R000.0256;22384 R000.0257;23053 R000.0258;23053 R000.0259;23401 R000.0260;23564 R000.0261;23757 R000.0262;23757 R000.0263;23950 R000.0264;23824 R000.0265;24010 R000.0266;24010 R000.0267;24092 R000.0268"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.More.x4_635_0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04607 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-94233) 16777216, degreeTerms% "04607 1;04611 -1;16452 -1;16602 -1;17759 -1;17839 -1;17804 -1;17884 -1;21581 -1;21602 -1;22247 -1;22302 -1;22823 -1;22865 -1;22980 -1;23046 -1;23344 -1;23395 -1;22253 -1;22308 -1;22828 -1;22870 -1;22987 -1;23053 -1;23350 -1;23401 -1;23709 -1;23757 -1;23926 -1;23950 -1;23977 -1;24010 -1;24047 -1;24092 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04611 R000.0300;16452 R000.0269;16602 R000.0238;17759 R000.0270;17839 R000.0240;17804 R000.0271;17884 R000.0242;21581 R000.0272;21602 R000.0244;22247 R000.0273;22302 R000.0246;22823 R000.0274;22865 R000.0248;22980 R000.0275;23046 R000.0250;23344 R000.0276;23395 R000.0252;22253 R000.0277;22308 R000.0254;22828 R000.0278;22870 R000.0256;22987 R000.0279;23053 R000.0258;23350 R000.0280;23401 R000.0260;23709 R000.0281;23757 R000.0262;23926 R000.0282;23950 R000.0264;23977 R000.0283;24010 R000.0266;24047 R000.0284;24092 R000.0268"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.More.x4_635_1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-94233) 16777216, degreeTerms% "04607 1;04611 -1;16452 -1;16602 -1;17759 -1;17839 -1;17804 -1;17884 -1;21581 -1;21602 -1;22247 -1;22302 -1;22823 -1;22865 -1;22980 -1;23046 -1;23344 -1;23395 -1;22253 -1;22308 -1;22828 -1;22870 -1;22987 -1;23053 -1;23350 -1;23401 -1;23709 -1;23757 -1;23926 -1;23950 -1;23977 -1;24010 -1;24047 -1;24092 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04607 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1511873) 67108864, degreeTerms% "04607 1;04610 -1;16477 -1;16633 -1;17804 -2;17884 -2;21581 -1;21602 -1;22340 -1;22379 -1;22980 -2;23046 -2;23344 -1;23395 -1;22345 -1;22384 -1;22987 -2;23053 -2;23350 -1;23401 -1;23790 -1;23824 -1;23977 -2;24010 -2;24047 -1;24092 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04610 P003.0967;16477 R000.0293;16633 R000.0241;17804 R000.0271;17884 R000.0242;17804 R000.0286;17884 R000.0243;21581 R000.0272;21602 R000.0244;22340 R000.0294;22379 R000.0249;22980 R000.0275;23046 R000.0250;22980 R000.0288;23046 R000.0251;23344 R000.0276;23395 R000.0252;22345 R000.0295;22384 R000.0257;22987 R000.0279;23053 R000.0258;22987 R000.0290;23053 R000.0259;23350 R000.0280;23401 R000.0260;23790 R000.0296;23824 R000.0265;23977 R000.0283;24010 R000.0266;23977 R000.0292;24010 R000.0267;24047 R000.0284;24092 R000.0268"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.More.x4_635_3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04607 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-76723) 8388608, degreeTerms% "04607 1;04609 -1;21647 -1;21713 -1;22247 -2;22302 -2;22823 -1;22865 -1;22340 -1;22379 -1;22980 -2;23046 -2;23344 -1;23395 -1;23537 -1;23564 -1;23709 -2;23757 -2;23926 -1;23950 -1;23790 -1;23824 -1;23977 -2;24010 -2;24047 -1;24092 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04609 P003.0967;21647 R000.0298;21713 R000.0245;22247 R000.0273;22302 R000.0246;22247 R000.0287;22302 R000.0247;22823 R000.0274;22865 R000.0248;22340 R000.0294;22379 R000.0249;22980 R000.0275;23046 R000.0250;22980 R000.0288;23046 R000.0251;23344 R000.0276;23395 R000.0252;23537 R000.0299;23564 R000.0261;23709 R000.0281;23757 R000.0262;23709 R000.0291;23757 R000.0263;23926 R000.0282;23950 R000.0264;23790 R000.0296;23824 R000.0265;23977 R000.0283;24010 R000.0266;23977 R000.0292;24010 R000.0267;24047 R000.0284;24092 R000.0268"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.More.x4_635_4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04607 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1786967) 67108864, degreeTerms% "04607 1;04608 -1;21658 -1;21724 -1;22253 -2;22308 -2;22828 -1;22870 -1;22345 -1;22384 -1;22987 -2;23053 -2;23350 -1;23401 -1;23537 -1;23564 -1;23709 -2;23757 -2;23926 -1;23950 -1;23790 -1;23824 -1;23977 -2;24010 -2;24047 -1;24092 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04608 P003.0967;21658 R000.0301;21724 R000.0253;22253 R000.0277;22308 R000.0254;22253 R000.0289;22308 R000.0255;22828 R000.0278;22870 R000.0256;22345 R000.0295;22384 R000.0257;22987 R000.0279;23053 R000.0258;22987 R000.0290;23053 R000.0259;23350 R000.0280;23401 R000.0260;23537 R000.0299;23564 R000.0261;23709 R000.0281;23757 R000.0262;23709 R000.0291;23757 R000.0263;23926 R000.0282;23950 R000.0264;23790 R000.0296;23824 R000.0265;23977 R000.0283;24010 R000.0266;23977 R000.0292;24010 R000.0267;24047 R000.0284;24092 R000.0268"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.DegreeTransfer.More.x4_635_5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02196 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-504637) 33554432, degreeTerms% "02196 1;02201 -1;04619 -1;06570 -1;06584 -1;09027 -1;06753 -1;09283 -1;09297 -1;12197 -1;12371 -1;12727 -1;12734 -1;13457 -1;12953 -1;13787 -1;13801 -1;14299 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02201 P003.0966;04619 P003.0967;06570 P003.0968;06584 P003.0969;09027 P003.0970;06753 P003.0971;09283 P003.0972;09297 P003.0973;12197 P003.0974;12371 P003.0975;12727 P003.0976;12734 P003.0977;13457 P003.0978;12953 P003.0979;13787 P003.0980;13801 P003.0981;14299 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02196 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-538591) 33554432, degreeTerms% "02196 1;02200 -1;05330 -1;06570 -1;07556 -1;09027 -1;08774 -1;09283 -1;12078 -1;12197 -1;09970 -1;12727 -1;11061 -1;13457 -1;13584 -1;13787 -1;14023 -1;14299 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02200 P003.0966;05330 P003.0983;06570 P003.0968;07556 P003.0984;09027 P003.0970;08774 P003.0985;09283 P003.0972;12078 P003.0986;12197 P003.0974;09970 P003.0987;12727 P003.0976;11061 P003.0988;13457 P003.0978;13584 P003.0989;13787 P003.0980;14023 P003.0990;14299 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03584
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03600

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02196 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-7258167) 67108864, degreeTerms% "02196 1;02199 -1;05400 -1;06584 -1;07556 -1;09027 -1;08795 -1;09297 -1;12078 -1;12197 -1;10019 -1;12734 -1;11061 -1;13457 -1;13598 -1;13801 -1;14023 -1;14299 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02199 P003.0966;05400 P003.0991;06584 P003.0969;07556 P003.0984;09027 P003.0970;08795 P003.0992;09297 P003.0973;12078 P003.0986;12197 P003.0974;10019 P003.0993;12734 P003.0977;11061 P003.0988;13457 P003.0978;13598 P003.0994;13801 P003.0981;14023 P003.0990;14299 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02196 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2049217) 33554432, degreeTerms% "02196 1;02198 -1;05855 -1;06753 -1;08774 -1;09283 -1;08795 -1;09297 -1;12078 -1;12197 -1;12770 -1;12953 -1;13584 -1;13787 -1;13598 -1;13801 -1;14023 -1;14299 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02198 P003.0966;05855 P003.1006;06753 P003.0971;08774 P003.0985;09283 P003.0972;08795 P003.0992;09297 P003.0973;12078 P003.0986;12197 P003.0974;12770 P003.1003;12953 P003.0979;13584 P003.0989;13787 P003.0980;13598 P003.0994;13801 P003.0981;14023 P003.0990;14299 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02196 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-7744715) 67108864, degreeTerms% "02196 1;02197 -1;08566 -1;12371 -1;09970 -1;12727 -1;10019 -1;12734 -1;11061 -1;13457 -1;12770 -1;12953 -1;13584 -1;13787 -1;13598 -1;13801 -1;14023 -1;14299 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02197 P003.0966;08566 P003.0997;12371 P003.0975;09970 P003.0987;12727 P003.0976;10019 P003.0993;12734 P003.0977;11061 P003.0988;13457 P003.0978;12770 P003.1003;12953 P003.0979;13584 P003.0989;13787 P003.0980;13598 P003.0994;13801 P003.0981;14023 P003.0990;14299 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04613 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-711899) 33554432, degreeTerms% "04613 1;04619 -1;16161 -1;16603 -1;16605 -1;17841 -1;16631 -1;17883 -1;17885 -1;21603 -1;21714 -1;22303 -1;22304 -1;22866 -1;22378 -1;23045 -1;23047 -1;23396 -1;21725 -1;22309 -1;22310 -1;22871 -1;22383 -1;23052 -1;23054 -1;23402 -1;23565 -1;23758 -1;23759 -1;23951 -1;23823 -1;24009 -1;24011 -1;24093 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04619 P003.0967;16161 R000.0237;16603 R000.0238;16605 R000.0239;17841 R000.0240;16631 R000.0241;17883 R000.0242;17885 R000.0243;21603 R000.0244;21714 R000.0245;22303 R000.0246;22304 R000.0247;22866 R000.0248;22378 R000.0249;23045 R000.0250;23047 R000.0251;23396 R000.0252;21725 R000.0253;22309 R000.0254;22310 R000.0255;22871 R000.0256;22383 R000.0257;23052 R000.0258;23054 R000.0259;23402 R000.0260;23565 R000.0261;23758 R000.0262;23759 R000.0263;23951 R000.0264;23823 R000.0265;24009 R000.0266;24011 R000.0267;24093 R000.0268"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.More.x4_635_0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04613 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1695995) 67108864, degreeTerms% "04613 1;04618 -1;16453 -1;16603 -1;17760 -1;17841 -1;17803 -1;17883 -1;21582 -1;21603 -1;22248 -1;22303 -1;22824 -1;22866 -1;22979 -1;23045 -1;23345 -1;23396 -1;22254 -1;22309 -1;22829 -1;22871 -1;22986 -1;23052 -1;23351 -1;23402 -1;23710 -1;23758 -1;23927 -1;23951 -1;23976 -1;24009 -1;24048 -1;24093 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04618 P003.0967;16453 R000.0269;16603 R000.0238;17760 R000.0270;17841 R000.0240;17803 R000.0271;17883 R000.0242;21582 R000.0272;21603 R000.0244;22248 R000.0273;22303 R000.0246;22824 R000.0274;22866 R000.0248;22979 R000.0275;23045 R000.0250;23345 R000.0276;23396 R000.0252;22254 R000.0277;22309 R000.0254;22829 R000.0278;22871 R000.0256;22986 R000.0279;23052 R000.0258;23351 R000.0280;23402 R000.0260;23710 R000.0281;23758 R000.0262;23927 R000.0282;23951 R000.0264;23976 R000.0283;24009 R000.0266;24048 R000.0284;24093 R000.0268"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.More.x4_635_1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04613 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (951253) 67108864, degreeTerms% "04613 1;04617 -1;16455 -1;16605 -1;17760 -1;17841 -1;17806 -1;17885 -1;21582 -1;21603 -1;22249 -1;22304 -1;22824 -1;22866 -1;22981 -1;23047 -1;23345 -1;23396 -1;22255 -1;22310 -1;22829 -1;22871 -1;22988 -1;23054 -1;23351 -1;23402 -1;23711 -1;23759 -1;23927 -1;23951 -1;23978 -1;24011 -1;24048 -1;24093 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04617 P003.0967;16455 R000.0285;16605 R000.0239;17760 R000.0270;17841 R000.0240;17806 R000.0286;17885 R000.0243;21582 R000.0272;21603 R000.0244;22249 R000.0287;22304 R000.0247;22824 R000.0274;22866 R000.0248;22981 R000.0288;23047 R000.0251;23345 R000.0276;23396 R000.0252;22255 R000.0289;22310 R000.0255;22829 R000.0278;22871 R000.0256;22988 R000.0290;23054 R000.0259;23351 R000.0280;23402 R000.0260;23711 R000.0291;23759 R000.0263;23927 R000.0282;23951 R000.0264;23978 R000.0292;24011 R000.0267;24048 R000.0284;24093 R000.0268"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.More.x4_635_2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04613 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-12773) 33554432, degreeTerms% "04613 1;04616 -1;16475 -1;16631 -1;17803 -1;17883 -1;17806 -1;17885 -1;21582 -1;21603 -1;22339 -1;22378 -1;22979 -1;23045 -1;22981 -1;23047 -1;23345 -1;23396 -1;22344 -1;22383 -1;22986 -1;23052 -1;22988 -1;23054 -1;23351 -1;23402 -1;23789 -1;23823 -1;23976 -1;24009 -1;23978 -1;24011 -1;24048 -1;24093 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04616 P003.0967;16475 R000.0293;16631 R000.0241;17803 R000.0271;17883 R000.0242;17806 R000.0286;17885 R000.0243;21582 R000.0272;21603 R000.0244;22339 R000.0294;22378 R000.0249;22979 R000.0275;23045 R000.0250;22981 R000.0288;23047 R000.0251;23345 R000.0276;23396 R000.0252;22344 R000.0295;22383 R000.0257;22986 R000.0279;23052 R000.0258;22988 R000.0290;23054 R000.0259;23351 R000.0280;23402 R000.0260;23789 R000.0296;23823 R000.0265;23976 R000.0283;24009 R000.0266;23978 R000.0292;24011 R000.0267;24048 R000.0284;24093 R000.0268"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.DegreeTransfer.More.x4_635_3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04613 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1588441) 33554432, degreeTerms% "04613 1;04615 -1;21648 -1;21714 -1;22248 -1;22303 -1;22249 -1;22304 -1;22824 -1;22866 -1;22339 -1;22378 -1;22979 -1;23045 -1;22981 -1;23047 -1;23345 -1;23396 -1;23538 -1;23565 -1;23710 -1;23758 -1;23711 -1;23759 -1;23927 -1;23951 -1;23789 -1;23823 -1;23976 -1;24009 -1;23978 -1;24011 -1;24048 -1;24093 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04615 P003.0967;21648 R000.0298;21714 R000.0245;22248 R000.0273;22303 R000.0246;22249 R000.0287;22304 R000.0247;22824 R000.0274;22866 R000.0248;22339 R000.0294;22378 R000.0249;22979 R000.0275;23045 R000.0250;22981 R000.0288;23047 R000.0251;23345 R000.0276;23396 R000.0252;23538 R000.0299;23565 R000.0261;23710 R000.0281;23758 R000.0262;23711 R000.0291;23759 R000.0263;23927 R000.0282;23951 R000.0264;23789 R000.0296;23823 R000.0265;23976 R000.0283;24009 R000.0266;23978 R000.0292;24011 R000.0267;24048 R000.0284;24093 R000.0268"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.More.x4_635_4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04613 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (97325) 67108864, degreeTerms% "04613 1;04614 -1;21659 -1;21725 -1;22254 -1;22309 -1;22255 -1;22310 -1;22829 -1;22871 -1;22344 -1;22383 -1;22986 -1;23052 -1;22988 -1;23054 -1;23351 -1;23402 -1;23538 -1;23565 -1;23710 -1;23758 -1;23711 -1;23759 -1;23927 -1;23951 -1;23789 -1;23823 -1;23976 -1;24009 -1;23978 -1;24011 -1;24048 -1;24093 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04614 P003.0967;21659 R000.0301;21725 R000.0253;22254 R000.0277;22309 R000.0254;22255 R000.0289;22310 R000.0255;22829 R000.0278;22871 R000.0256;22344 R000.0295;22383 R000.0257;22986 R000.0279;23052 R000.0258;22988 R000.0290;23054 R000.0259;23351 R000.0280;23402 R000.0260;23538 R000.0299;23565 R000.0261;23710 R000.0281;23758 R000.0262;23711 R000.0291;23759 R000.0263;23927 R000.0282;23951 R000.0264;23789 R000.0296;23823 R000.0265;23976 R000.0283;24009 R000.0266;23978 R000.0292;24011 R000.0267;24048 R000.0284;24093 R000.0268"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.DegreeTransfer.More.x4_635_5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00526 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-52913) 4194304, degreeTerms% "00526 1;00527 -1;02217 -1;02794 -2;03279 -1;03272 -1;03522 -2;03643 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00527 P001.0478;02217 P002.0814;02794 P002.0778;02794 P002.0772;03279 P003.1007;03272 P002.0781;03522 P002.0779;03522 P002.0774;03643 P002.0775"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00526 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (21373) 16777216, degreeTerms% "00526 1;00532 -1;01451 -1;02794 -1;01753 -1;03279 -1;02787 -1;03522 -1;03276 -1;03643 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00532 P003.0998;01451 P002.0776;01753 P002.0909;02787 P002.0777;03276 P002.0771;02794 P002.0778;03279 P003.1007;03522 P002.0779;03643 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (21373) 16777216, degreeTerms% "00526 1;00532 -1;01451 -1;02794 -1;01753 -1;03279 -1;02787 -1;03522 -1;03276 -1;03643 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00526 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-513459) 67108864, degreeTerms% "00526 1;00529 -1;02207 -1;03272 -1;02787 -2;03522 -2;03276 -1;03643 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00529 P001.0478;02207 P002.0780;02787 P002.0777;02787 P002.0770;03276 P002.0771;03272 P002.0781;03522 P002.0779;03522 P002.0774;03643 P002.0775"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02213 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-33843) 16777216, degreeTerms% "02213 1;02217 -1;04624 -1;06591 -2;09033 -1;06810 -1;09324 -2;12203 -1;12427 -1;12590 -2;13392 -1;13029 -1;13807 -2;14305 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02217 P003.0966;04624 P003.0967;06591 P003.0968;06591 P003.0969;09033 P003.0970;06810 P003.0971;09324 P003.0972;09324 P003.0973;12203 P003.0974;12427 P003.0975;12590 P003.0976;12590 P003.1002;13392 R000.0303;13029 P003.0979;13807 P003.1008;13807 P003.1009;14305 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02213 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (12207) 33554432, degreeTerms% "02213 1;02216 -1;05267 -1;06591 -1;07477 -1;09033 -1;08844 -1;09324 -1;12088 -1;12203 -1;09802 -1;12590 -1;10973 -1;13392 -1;13604 -1;13807 -1;14029 -1;14305 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02216 P003.1001;05267 P003.0983;06591 P003.0968;07477 P003.0984;09033 P003.0970;08844 P003.0985;09324 P003.0972;12088 P003.0986;12203 P003.0974;09802 P003.0987;12590 P003.0976;10973 R000.0304;13392 R000.0303;13604 P003.1010;13807 P003.1008;14029 P003.0990;14305 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (12207) 33554432, degreeTerms% "02213 1;02216 -1;05267 -1;06591 -1;07477 -1;09033 -1;08844 -1;09324 -1;12088 -1;12203 -1;09802 -1;12590 -1;10973 -1;13392 -1;13604 -1;13807 -1;14029 -1;14305 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03600
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03616

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02213 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (625537) 67108864, degreeTerms% "02213 1;02215 -1;05883 -1;06810 -1;08844 -2;09324 -2;12088 -1;12203 -1;12829 -1;13029 -1;13604 -2;13807 -2;14029 -1;14305 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02215 P003.0966;05883 P003.1006;06810 P003.0971;08844 P003.0985;09324 P003.0972;08844 P003.0992;09324 P003.0973;12088 P003.0986;12203 P003.0974;12829 P003.1003;13029 P003.0979;13604 P003.1010;13807 P003.1008;13604 P003.1011;13807 P003.1009;14029 P003.0990;14305 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02213 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-143709) 16777216, degreeTerms% "02213 1;02214 -1;08599 -1;12427 -1;09802 -2;12590 -2;10973 -1;13392 -1;12829 -1;13029 -1;13604 -2;13807 -2;14029 -1;14305 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02214 P003.0966;08599 P003.0997;12427 P003.0975;09802 P003.0987;12590 P003.0976;09802 P003.0993;12590 P003.1002;10973 R000.0304;13392 R000.0303;12829 P003.1003;13029 P003.0979;13604 P003.1010;13807 P003.1008;13604 P003.1011;13807 P003.1009;14029 P003.0990;14305 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04620 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-53345) 16777216, degreeTerms% "04620 1;04624 -1;16162 -1;16606 -2;17842 -1;16640 -1;17889 -2;21604 -1;21729 -2;22320 -4;22881 -2;22395 -2;23073 -4;23417 -2;23570 -1;23770 -2;23952 -1;23836 -1;24012 -2;24094 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04624 P003.0967;16162 R000.0237;16606 R000.0238;16606 R000.0239;17842 R000.0240;16640 R000.0241;17889 R000.0242;17889 R000.0243;21604 R000.0244;21729 R000.0245;22320 R000.0246;22320 R000.0247;22881 R000.0248;22395 R000.0249;23073 R000.0250;23073 R000.0251;23417 R000.0252;21729 R000.0253;22320 R000.0254;22320 R000.0255;22881 R000.0256;22395 R000.0257;23073 R000.0258;23073 R000.0259;23417 R000.0260;23570 R000.0261;23770 R000.0262;23770 R000.0263;23952 R000.0264;23836 R000.0265;24012 R000.0305;24012 R000.0306;24094 R000.0268"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.More.x4_635_0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04620 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-101185) 67108864, degreeTerms% "04620 1;04623 -1;16456 -1;16606 -1;17761 -1;17842 -1;17813 -1;17889 -1;21584 -1;21604 -1;22265 -2;22320 -2;22839 -2;22881 -2;23007 -2;23073 -2;23366 -2;23417 -2;23722 -1;23770 -1;23928 -1;23952 -1;23979 -1;24012 -1;24049 -1;24094 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04623 R000.0300;16456 R000.0269;16606 R000.0238;17761 R000.0270;17842 R000.0240;17813 R000.0271;17889 R000.0242;21584 R000.0272;21604 R000.0244;22265 R000.0273;22320 R000.0246;22839 R000.0274;22881 R000.0248;23007 R000.0275;23073 R000.0250;23366 R000.0276;23417 R000.0252;22265 R000.0277;22320 R000.0254;22839 R000.0278;22881 R000.0256;23007 R000.0279;23073 R000.0258;23366 R000.0280;23417 R000.0260;23722 R000.0281;23770 R000.0262;23928 R000.0282;23952 R000.0264;23979 R000.0307;24012 R000.0305;24049 R000.0284;24094 R000.0268"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.More.x4_635_1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-101185) 67108864, degreeTerms% "04620 1;04623 -1;16456 -1;16606 -1;17761 -1;17842 -1;17813 -1;17889 -1;21584 -1;21604 -1;22265 -2;22320 -2;22839 -2;22881 -2;23007 -2;23073 -2;23366 -2;23417 -2;23722 -1;23770 -1;23928 -1;23952 -1;23979 -1;24012 -1;24049 -1;24094 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04620 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-740837) 67108864, degreeTerms% "04620 1;04622 -1;16484 -1;16640 -1;17813 -2;17889 -2;21584 -1;21604 -1;22356 -2;22395 -2;23007 -4;23073 -4;23366 -2;23417 -2;23802 -1;23836 -1;23979 -2;24012 -2;24049 -1;24094 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04622 P003.0967;16484 R000.0293;16640 R000.0241;17813 R000.0271;17889 R000.0242;17813 R000.0286;17889 R000.0243;21584 R000.0272;21604 R000.0244;22356 R000.0294;22395 R000.0249;23007 R000.0275;23073 R000.0250;23007 R000.0288;23073 R000.0251;23366 R000.0276;23417 R000.0252;22356 R000.0295;22395 R000.0257;23007 R000.0279;23073 R000.0258;23007 R000.0290;23073 R000.0259;23366 R000.0280;23417 R000.0260;23802 R000.0296;23836 R000.0265;23979 R000.0307;24012 R000.0305;23979 R000.0308;24012 R000.0306;24049 R000.0284;24094 R000.0268"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.DegreeTransfer.More.x4_635_3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04620 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-224837) 33554432, degreeTerms% "04620 1;04621 -1;21663 -1;21729 -1;22265 -2;22320 -2;22839 -1;22881 -1;22356 -1;22395 -1;23007 -2;23073 -2;23366 -1;23417 -1;23543 -1;23570 -1;23722 -2;23770 -2;23928 -1;23952 -1;23802 -1;23836 -1;23979 -2;24012 -2;24049 -1;24094 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04621 R000.0297;21663 R000.0298;21729 R000.0245;22265 R000.0273;22320 R000.0246;22265 R000.0287;22320 R000.0247;22839 R000.0274;22881 R000.0248;22356 R000.0294;22395 R000.0249;23007 R000.0275;23073 R000.0250;23007 R000.0288;23073 R000.0251;23366 R000.0276;23417 R000.0252;23543 R000.0299;23570 R000.0261;23722 R000.0281;23770 R000.0262;23722 R000.0291;23770 R000.0263;23928 R000.0282;23952 R000.0264;23802 R000.0296;23836 R000.0265;23979 R000.0307;24012 R000.0305;23979 R000.0308;24012 R000.0306;24049 R000.0284;24094 R000.0268"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.DegreeTransfer.More.x4_635_4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-224837) 33554432, degreeTerms% "04620 1;04621 -1;21663 -1;21729 -1;22265 -2;22320 -2;22839 -1;22881 -1;22356 -1;22395 -1;23007 -2;23073 -2;23366 -1;23417 -1;23543 -1;23570 -1;23722 -2;23770 -2;23928 -1;23952 -1;23802 -1;23836 -1;23979 -2;24012 -2;24049 -1;24094 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00542 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-864257) 8388608, degreeTerms% "00542 1;00543 -1;02238 -1;02849 -1;02891 -1;03312 -1;03211 -1;03550 -1;03563 -1;03667 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00543 P001.0478;02238 P002.0814;02849 P002.0778;02891 P002.0772;03312 P003.1007;03211 P002.0781;03550 P002.0779;03563 P002.0774;03667 P002.0775"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00542 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-653723) 67108864, degreeTerms% "00542 1;00562 -1;01467 -1;02849 -1;01761 -1;03312 -1;02808 -1;03550 -1;03288 -1;03667 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00562 P001.0478;01467 P002.0776;01761 P002.0909;02808 P002.0777;03288 P002.0771;02849 P002.0778;03312 P003.1007;03550 P002.0779;03667 P002.0775"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00542 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-23305) 4194304, degreeTerms% "00542 1;00552 -1;01504 -1;02891 -1;01761 -1;03312 -1;02863 -1;03563 -1;03288 -1;03667 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00552 P001.0478;01504 P002.0768;01761 P002.0909;02863 P002.0770;03288 P002.0771;02891 P002.0772;03312 P003.1007;03563 P002.0774;03667 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00542 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-66159) 16777216, degreeTerms% "00542 1;00546 -1;02091 -1;03211 -1;02808 -1;03550 -1;02863 -1;03563 -1;03288 -1;03667 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00546 P001.0478;02091 P002.0780;02808 P002.0777;02863 P002.0770;03288 P002.0771;03211 P002.0781;03550 P002.0779;03563 P002.0774;03667 P002.0775"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02233 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (139503) 33554432, degreeTerms% "02233 1;02238 -1;04630 -1;06598 -1;06612 -1;09047 -1;06792 -1;09310 -1;09337 -1;12216 -1;12433 -1;12611 -1;12625 -1;13404 -1;13023 -1;13813 -1;13819 -1;14312 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02238 P003.0966;04630 P003.0967;06598 P003.0968;06612 P003.0969;09047 P003.0970;06792 P003.0971;09310 P003.0972;09337 P003.0973;12216 P003.0974;12433 P003.0975;12611 P003.0976;12625 P003.1002;13404 R000.0303;13023 P003.0979;13813 P003.1008;13819 P003.1009;14312 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02233 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (195783) 33554432, degreeTerms% "02233 1;02237 -1;05274 -1;06598 -1;07489 -1;09047 -1;08816 -1;09310 -1;12095 -1;12216 -1;09823 -1;12611 -1;10985 -1;13404 -1;13610 -1;13813 -1;14036 -1;14312 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02237 P003.0966;05274 P003.0983;06598 P003.0968;07489 P003.0984;09047 P003.0970;08816 P003.0985;09310 P003.0972;12095 P003.0986;12216 P003.0974;09823 P003.0987;12611 P003.0976;10985 R000.0304;13404 R000.0303;13610 P003.1010;13813 P003.1008;14036 P003.0990;14312 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02233 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-42571) 8388608, degreeTerms% "02233 1;02236 -1;05302 -1;06612 -1;07489 -1;09047 -1;08858 -1;09337 -1;12095 -1;12216 -1;09837 -1;12625 -1;10985 -1;13404 -1;13616 -1;13819 -1;14036 -1;14312 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02236 P003.0966;05302 P003.0991;06612 P003.0969;07489 P003.0984;09047 P003.0970;08858 P003.0992;09337 P003.0973;12095 P003.0986;12216 P003.0974;09837 P003.0993;12625 P003.1002;10985 R000.0304;13404 R000.0303;13616 P003.1011;13819 P003.1009;14036 P003.0990;14312 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02233 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-141183) 67108864, degreeTerms% "02233 1;02235 -1;05862 -1;06792 -1;08816 -1;09310 -1;08858 -1;09337 -1;12095 -1;12216 -1;12793 -1;13023 -1;13610 -1;13813 -1;13616 -1;13819 -1;14036 -1;14312 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02235 P003.0966;05862 P003.1006;06792 P003.0971;08816 P003.0985;09310 P003.0972;08858 P003.0992;09337 P003.0973;12095 P003.0986;12216 P003.0974;12793 P003.1003;13023 P003.0979;13610 P003.1010;13813 P003.1008;13616 P003.1011;13819 P003.1009;14036 P003.0990;14312 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03616
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03632

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02233 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2693529) 67108864, degreeTerms% "02233 1;02234 -1;08612 -1;12433 -1;09823 -1;12611 -1;09837 -1;12625 -1;10985 -1;13404 -1;12793 -1;13023 -1;13610 -1;13813 -1;13616 -1;13819 -1;14036 -1;14312 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02234 P003.0966;08612 P003.0997;12433 P003.0975;09823 P003.0987;12611 P003.0976;09837 P003.0993;12625 P003.1002;10985 R000.0304;13404 R000.0303;12793 P003.1003;13023 P003.0979;13610 P003.1010;13813 P003.1008;13616 P003.1011;13819 P003.1009;14036 P003.0990;14312 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04625 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-679053) 33554432, degreeTerms% "04625 1;04630 -1;16163 -1;16607 -1;16609 -1;17844 -1;16637 -1;17887 -1;17891 -1;21606 -1;21730 -2;22321 -2;22322 -2;22882 -2;22394 -2;23071 -2;23074 -2;23418 -2;23571 -1;23771 -1;23772 -1;23953 -1;23835 -1;24013 -1;24014 -1;24095 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04630 P003.0967;16163 R000.0237;16607 R000.0238;16609 R000.0239;17844 R000.0240;16637 R000.0241;17887 R000.0242;17891 R000.0243;21606 R000.0244;21730 R000.0245;22321 R000.0246;22322 R000.0247;22882 R000.0248;22394 R000.0249;23071 R000.0250;23074 R000.0251;23418 R000.0252;21730 R000.0253;22321 R000.0254;22322 R000.0255;22882 R000.0256;22394 R000.0257;23071 R000.0258;23074 R000.0259;23418 R000.0260;23571 R000.0261;23771 R000.0262;23772 R000.0263;23953 R000.0264;23835 R000.0265;24013 R000.0266;24014 R000.0306;24095 R000.0268"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.DegreeTransfer.More.x4_635_0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04625 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-837945) 67108864, degreeTerms% "04625 1;04629 -1;16457 -1;16607 -1;17762 -1;17844 -1;17809 -1;17887 -1;21585 -1;21606 -1;22266 -2;22321 -2;22840 -2;22882 -2;23005 -2;23071 -2;23367 -2;23418 -2;23723 -1;23771 -1;23929 -1;23953 -1;23980 -1;24013 -1;24050 -1;24095 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04629 P003.0967;16457 R000.0269;16607 R000.0238;17762 R000.0270;17844 R000.0240;17809 R000.0271;17887 R000.0242;21585 R000.0272;21606 R000.0244;22266 R000.0273;22321 R000.0246;22840 R000.0274;22882 R000.0248;23005 R000.0275;23071 R000.0250;23367 R000.0276;23418 R000.0252;22266 R000.0277;22321 R000.0254;22840 R000.0278;22882 R000.0256;23005 R000.0279;23071 R000.0258;23367 R000.0280;23418 R000.0260;23723 R000.0281;23771 R000.0262;23929 R000.0282;23953 R000.0264;23980 R000.0283;24013 R000.0266;24050 R000.0284;24095 R000.0268"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.DegreeTransfer.More.x4_635_1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04625 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (9011) 4194304, degreeTerms% "04625 1;04628 -1;16459 -1;16609 -1;17762 -1;17844 -1;17815 -1;17891 -1;21585 -1;21606 -1;22267 -2;22322 -2;22840 -2;22882 -2;23008 -2;23074 -2;23367 -2;23418 -2;23724 -1;23772 -1;23929 -1;23953 -1;23981 -1;24014 -1;24050 -1;24095 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04628 P003.0967;16459 R000.0285;16609 R000.0239;17762 R000.0270;17844 R000.0240;17815 R000.0286;17891 R000.0243;21585 R000.0272;21606 R000.0244;22267 R000.0287;22322 R000.0247;22840 R000.0274;22882 R000.0248;23008 R000.0288;23074 R000.0251;23367 R000.0276;23418 R000.0252;22267 R000.0289;22322 R000.0255;22840 R000.0278;22882 R000.0256;23008 R000.0290;23074 R000.0259;23367 R000.0280;23418 R000.0260;23724 R000.0291;23772 R000.0263;23929 R000.0282;23953 R000.0264;23981 R000.0308;24014 R000.0306;24050 R000.0284;24095 R000.0268"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.DegreeTransfer.More.x4_635_2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04625 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (679795) 67108864, degreeTerms% "04625 1;04627 -1;16481 -1;16637 -1;17809 -1;17887 -1;17815 -1;17891 -1;21585 -1;21606 -1;22355 -2;22394 -2;23005 -2;23071 -2;23008 -2;23074 -2;23367 -2;23418 -2;23801 -1;23835 -1;23980 -1;24013 -1;23981 -1;24014 -1;24050 -1;24095 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04627 P003.0967;16481 R000.0293;16637 R000.0241;17809 R000.0271;17887 R000.0242;17815 R000.0286;17891 R000.0243;21585 R000.0272;21606 R000.0244;22355 R000.0294;22394 R000.0249;23005 R000.0275;23071 R000.0250;23008 R000.0288;23074 R000.0251;23367 R000.0276;23418 R000.0252;22355 R000.0295;22394 R000.0257;23005 R000.0279;23071 R000.0258;23008 R000.0290;23074 R000.0259;23367 R000.0280;23418 R000.0260;23801 R000.0296;23835 R000.0265;23980 R000.0283;24013 R000.0266;23981 R000.0308;24014 R000.0306;24050 R000.0284;24095 R000.0268"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.DegreeTransfer.More.x4_635_3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04625 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1027781) 33554432, degreeTerms% "04625 1;04626 -1;21664 -1;21730 -1;22266 -1;22321 -1;22267 -1;22322 -1;22840 -1;22882 -1;22355 -1;22394 -1;23005 -1;23071 -1;23008 -1;23074 -1;23367 -1;23418 -1;23544 -1;23571 -1;23723 -1;23771 -1;23724 -1;23772 -1;23929 -1;23953 -1;23801 -1;23835 -1;23980 -1;24013 -1;23981 -1;24014 -1;24050 -1;24095 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04626 R000.0297;21664 R000.0298;21730 R000.0245;22266 R000.0273;22321 R000.0246;22267 R000.0287;22322 R000.0247;22840 R000.0274;22882 R000.0248;22355 R000.0294;22394 R000.0249;23005 R000.0275;23071 R000.0250;23008 R000.0288;23074 R000.0251;23367 R000.0276;23418 R000.0252;23544 R000.0299;23571 R000.0261;23723 R000.0281;23771 R000.0262;23724 R000.0291;23772 R000.0263;23929 R000.0282;23953 R000.0264;23801 R000.0296;23835 R000.0265;23980 R000.0283;24013 R000.0266;23981 R000.0308;24014 R000.0306;24050 R000.0284;24095 R000.0268"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.DegreeTransfer.More.x4_635_4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1027781) 33554432, degreeTerms% "04625 1;04626 -1;21664 -1;21730 -1;22266 -1;22321 -1;22267 -1;22322 -1;22840 -1;22882 -1;22355 -1;22394 -1;23005 -1;23071 -1;23008 -1;23074 -1;23367 -1;23418 -1;23544 -1;23571 -1;23723 -1;23771 -1;23724 -1;23772 -1;23929 -1;23953 -1;23801 -1;23835 -1;23980 -1;24013 -1;23981 -1;24014 -1;24050 -1;24095 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00577 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1800057) 67108864, degreeTerms% "00577 1;00578 -1;02259 -1;02938 -1;03064 -1;03469 -1;03103 -1;03526 -1;03605 -1;03704 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00578 P001.0478;02259 P002.0814;02938 P002.0820;03064 P002.0772;03469 P003.1007;03103 P002.0781;03526 P002.0813;03605 P002.0774;03704 P002.0775"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00577 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (407467) 33554432, degreeTerms% "00577 1;00597 -1;01525 -1;02938 -1;01777 -1;03469 -1;02790 -1;03526 -1;03337 -1;03704 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00597 P001.0478;01525 P002.0776;01777 P002.0909;02790 P002.0817;03337 P002.0771;02938 P002.0820;03469 P003.1007;03526 P002.0813;03704 P002.0775"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00577 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1597245) 33554432, degreeTerms% "00577 1;00587 -1;01662 -1;03064 -1;01777 -1;03469 -1;03023 -1;03605 -1;03337 -1;03704 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00587 P001.0478;01662 P002.0768;01777 P002.0909;03023 P002.0770;03337 P002.0771;03064 P002.0772;03469 P003.1007;03605 P002.0774;03704 P002.0775"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00577 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-478097) 16777216, degreeTerms% "00577 1;00581 -1;02033 -1;03103 -1;02790 -1;03526 -1;03023 -1;03605 -1;03337 -1;03704 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00581 P001.0478;02033 P002.0780;02790 P002.0817;03023 P002.0770;03337 P002.0771;03103 P002.0781;03526 P002.0813;03605 P002.0774;03704 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02254 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-77193) 16777216, degreeTerms% "02254 1;02259 -1;04636 -1;06619 -1;06654 -1;09081 -1;06772 -1;09303 -1;09351 -1;12228 -1;12439 -1;12714 -1;12739 -1;13446 -1;13010 -1;13808 -1;13825 -1;14319 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02259 P003.0966;04636 P003.0967;06619 P003.0968;06654 P003.0969;09081 P003.0970;06772 P003.0971;09303 P003.0972;09351 P003.0973;12228 P003.0974;12439 P003.0975;12714 P003.0976;12739 P003.1002;13446 R000.0303;13010 P003.0979;13808 P003.0980;13825 P003.1009;14319 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02254 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-786269) 67108864, degreeTerms% "02254 1;02258 -1;05309 -1;06619 -1;07532 -1;09081 -1;08809 -1;09303 -1;12107 -1;12228 -1;09949 -1;12714 -1;11049 -1;13446 -1;13605 -1;13808 -1;14043 -1;14319 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02258 P003.0966;05309 P003.0983;06619 P003.0968;07532 P003.0984;09081 P003.0970;08809 P003.0985;09303 P003.0972;12107 P003.0986;12228 P003.0974;09949 P003.0987;12714 P003.0976;11049 R000.0304;13446 R000.0303;13605 P003.0989;13808 P003.0980;14043 P003.0990;14319 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02254 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (23543) 4194304, degreeTerms% "02254 1;02257 -1;05407 -1;06654 -1;07532 -1;09081 -1;08893 -1;09351 -1;12107 -1;12228 -1;10012 -1;12739 -1;11049 -1;13446 -1;13622 -1;13825 -1;14043 -1;14319 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02257 P003.0966;05407 P003.0991;06654 P003.0969;07532 P003.0984;09081 P003.0970;08893 P003.0992;09351 P003.0973;12107 P003.0986;12228 P003.0974;10012 P003.0993;12739 P003.1002;11049 R000.0304;13446 R000.0303;13622 P003.1011;13825 P003.1009;14043 P003.0990;14319 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02254 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (532565) 16777216, degreeTerms% "02254 1;02256 -1;05826 -1;06772 -1;08809 -1;09303 -1;08893 -1;09351 -1;12107 -1;12228 -1;12750 -1;13010 -1;13605 -1;13808 -1;13622 -1;13825 -1;14043 -1;14319 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02256 P003.0966;05826 P003.1006;06772 P003.0971;08809 P003.0985;09303 P003.0972;08893 P003.0992;09351 P003.0973;12107 P003.0986;12228 P003.0974;12750 P003.1003;13010 P003.0979;13605 P003.0989;13808 P003.0980;13622 P003.1011;13825 P003.1009;14043 P003.0990;14319 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02254 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-686255) 33554432, degreeTerms% "02254 1;02255 -1;08646 -1;12439 -1;09949 -1;12714 -1;10012 -1;12739 -1;11049 -1;13446 -1;12750 -1;13010 -1;13605 -1;13808 -1;13622 -1;13825 -1;14043 -1;14319 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02255 P003.0966;08646 P003.0997;12439 P003.0975;09949 P003.0987;12714 P003.0976;10012 P003.0993;12739 P003.1002;11049 R000.0304;13446 R000.0303;12750 P003.1003;13010 P003.0979;13605 P003.0989;13808 P003.0980;13622 P003.1011;13825 P003.1009;14043 P003.0990;14319 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03632
end
