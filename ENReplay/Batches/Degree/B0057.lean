module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639
public import ENReplay.DegreeTransfer.More
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R000
public import ENReplay.DegreeTransfer.R001
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayMaskMoves
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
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
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import ENReplay.Keys.P008
public import ENReplay.Keys.P014

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03648

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04631 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2408941) 67108864, degreeTerms% "04631 1;04636 -1;16164 -1;16610 -1;16615 -1;17849 -1;16634 -1;17886 -1;17893 -1;21608 -1;21731 -2;22323 -2;22325 -2;22883 -2;22392 -2;23070 -2;23075 -2;23419 -2;23572 -1;23773 -1;23775 -1;23954 -1;23833 -1;24012 -1;24015 -1;24096 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04636 P003.0967;16164 R000.0237;16610 R000.0238;16615 R000.0239;17849 R000.0240;16634 R000.0241;17886 R000.0242;17893 R000.0243;21608 R000.0244;21731 R000.0245;22323 R000.0246;22325 R000.0247;22883 R000.0248;22392 R000.0249;23070 R000.0250;23075 R000.0251;23419 R000.0252;21731 R000.0253;22323 R000.0254;22325 R000.0255;22883 R000.0256;22392 R000.0257;23070 R000.0258;23075 R000.0259;23419 R000.0260;23572 R000.0261;23773 R000.0262;23775 R000.0263;23954 R000.0264;23833 R000.0265;24012 R000.0266;24015 R000.0267;24096 R000.0268"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.DegreeTransfer.More.x4_635_0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04631 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1505567) 33554432, degreeTerms% "04631 1;04635 -1;16460 -1;16610 -1;17763 -1;17849 -1;17808 -1;17886 -1;21587 -1;21608 -1;22268 -2;22323 -2;22841 -2;22883 -2;23004 -2;23070 -2;23368 -2;23419 -2;23725 -1;23773 -1;23930 -1;23954 -1;23979 -1;24012 -1;24051 -1;24096 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04635 P003.0967;16460 R000.0269;16610 R000.0238;17763 R000.0270;17849 R000.0240;17808 R000.0271;17886 R000.0242;21587 R000.0272;21608 R000.0244;22268 R000.0273;22323 R000.0246;22841 R000.0274;22883 R000.0248;23004 R000.0275;23070 R000.0250;23368 R000.0276;23419 R000.0252;22268 R000.0277;22323 R000.0254;22841 R000.0278;22883 R000.0256;23004 R000.0279;23070 R000.0258;23368 R000.0280;23419 R000.0260;23725 R000.0281;23773 R000.0262;23930 R000.0282;23954 R000.0264;23979 R000.0283;24012 R000.0266;24051 R000.0284;24096 R000.0268"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.DegreeTransfer.More.x4_635_1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04631 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-464103) 67108864, degreeTerms% "04631 1;04634 -1;16465 -1;16615 -1;17763 -1;17849 -1;17820 -1;17893 -1;21587 -1;21608 -1;22270 -2;22325 -2;22841 -2;22883 -2;23009 -2;23075 -2;23368 -2;23419 -2;23727 -1;23775 -1;23930 -1;23954 -1;23982 -1;24015 -1;24051 -1;24096 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04634 P003.0967;16465 R000.0285;16615 R000.0239;17763 R000.0270;17849 R000.0240;17820 R000.0286;17893 R000.0243;21587 R000.0272;21608 R000.0244;22270 R000.0287;22325 R000.0247;22841 R000.0274;22883 R000.0248;23009 R000.0288;23075 R000.0251;23368 R000.0276;23419 R000.0252;22270 R000.0289;22325 R000.0255;22841 R000.0278;22883 R000.0256;23009 R000.0290;23075 R000.0259;23368 R000.0280;23419 R000.0260;23727 R000.0291;23775 R000.0263;23930 R000.0282;23954 R000.0264;23982 R000.0292;24015 R000.0267;24051 R000.0284;24096 R000.0268"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.DegreeTransfer.More.x4_635_2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04631 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-71253) 67108864, degreeTerms% "04631 1;04633 -1;16478 -1;16634 -1;17808 -1;17886 -1;17820 -1;17893 -1;21587 -1;21608 -1;22353 -2;22392 -2;23004 -2;23070 -2;23009 -2;23075 -2;23368 -2;23419 -2;23799 -1;23833 -1;23979 -1;24012 -1;23982 -1;24015 -1;24051 -1;24096 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04633 P003.0967;16478 R000.0293;16634 R000.0241;17808 R000.0271;17886 R000.0242;17820 R000.0286;17893 R000.0243;21587 R000.0272;21608 R000.0244;22353 R000.0294;22392 R000.0249;23004 R000.0275;23070 R000.0250;23009 R000.0288;23075 R000.0251;23368 R000.0276;23419 R000.0252;22353 R000.0295;22392 R000.0257;23004 R000.0279;23070 R000.0258;23009 R000.0290;23075 R000.0259;23368 R000.0280;23419 R000.0260;23799 R000.0296;23833 R000.0265;23979 R000.0283;24012 R000.0266;23982 R000.0292;24015 R000.0267;24051 R000.0284;24096 R000.0268"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.DegreeTransfer.More.x4_635_3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04631 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-605939) 33554432, degreeTerms% "04631 1;04632 -1;21665 -1;21731 -1;22268 -1;22323 -1;22270 -1;22325 -1;22841 -1;22883 -1;22353 -1;22392 -1;23004 -1;23070 -1;23009 -1;23075 -1;23368 -1;23419 -1;23545 -1;23572 -1;23725 -1;23773 -1;23727 -1;23775 -1;23930 -1;23954 -1;23799 -1;23833 -1;23979 -1;24012 -1;23982 -1;24015 -1;24051 -1;24096 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04632 R000.0297;21665 R000.0298;21731 R000.0245;22268 R000.0273;22323 R000.0246;22270 R000.0287;22325 R000.0247;22841 R000.0274;22883 R000.0248;22353 R000.0294;22392 R000.0249;23004 R000.0275;23070 R000.0250;23009 R000.0288;23075 R000.0251;23368 R000.0276;23419 R000.0252;23545 R000.0299;23572 R000.0261;23725 R000.0281;23773 R000.0262;23727 R000.0291;23775 R000.0263;23930 R000.0282;23954 R000.0264;23799 R000.0296;23833 R000.0265;23979 R000.0283;24012 R000.0266;23982 R000.0292;24015 R000.0267;24051 R000.0284;24096 R000.0268"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.DegreeTransfer.More.x4_635_4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-605939) 33554432, degreeTerms% "04631 1;04632 -1;21665 -1;21731 -1;22268 -1;22323 -1;22270 -1;22325 -1;22841 -1;22883 -1;22353 -1;22392 -1;23004 -1;23070 -1;23009 -1;23075 -1;23368 -1;23419 -1;23545 -1;23572 -1;23725 -1;23773 -1;23727 -1;23775 -1;23930 -1;23954 -1;23799 -1;23833 -1;23979 -1;24012 -1;23982 -1;24015 -1;24051 -1;24096 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00636 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-7903171) 67108864, degreeTerms% "00636 1;00637 -1;02275 -1;03014 -2;03485 -1;03120 -1;03570 -2;03732 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00637 P001.0478;02275 P002.0814;03014 P002.0820;03014 P002.0829;03485 P003.1007;03120 P002.0781;03570 P002.0813;03570 P002.0822;03732 P002.0775"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00636 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-112237) 16777216, degreeTerms% "00636 1;00646 -1;01583 -1;03014 -1;01809 -1;03485 -1;02866 -1;03570 -1;03395 -1;03732 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00646 P003.0998;01583 P002.0776;01809 P002.0909;02866 P002.0817;03395 P002.0771;03014 P002.0820;03485 P003.1007;03570 P002.0813;03732 P002.0775"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-112237) 16777216, degreeTerms% "00636 1;00646 -1;01583 -1;03014 -1;01809 -1;03485 -1;02866 -1;03570 -1;03395 -1;03732 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00636 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4163399) 67108864, degreeTerms% "00636 1;00640 -1;02054 -1;03120 -1;02866 -2;03570 -2;03395 -1;03732 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00640 P001.0478;02054 P002.0780;02866 P002.0817;02866 P002.0821;03395 P002.0771;03120 P002.0781;03570 P002.0813;03570 P002.0822;03732 P002.0775"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02271 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-139463) 67108864, degreeTerms% "02271 1;02275 -1;04641 -1;06633 -2;09087 -1;06778 -1;09317 -2;12234 -1;12444 -1;12721 -2;13452 -1;13016 -1;13820 -2;14325 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02275 P003.0966;04641 P003.0967;06633 P003.0968;06633 P003.0969;09087 P003.0970;06778 P003.0971;09317 P003.0972;09317 P003.0973;12234 P003.0974;12444 P003.0975;12721 P003.0976;12721 P003.1002;13452 R000.0303;13016 P003.0979;13820 P003.0980;13820 P003.0981;14325 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02271 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (258055) 67108864, degreeTerms% "02271 1;02274 -1;05337 -1;06633 -1;07545 -1;09087 -1;08830 -1;09317 -1;12119 -1;12234 -1;09963 -1;12721 -1;11055 -1;13452 -1;13617 -1;13820 -1;14049 -1;14325 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02274 P003.1001;05337 P003.0983;06633 P003.0968;07545 P003.0984;09087 P003.0970;08830 P003.0985;09317 P003.0972;12119 P003.0986;12234 P003.0974;09963 P003.0987;12721 P003.0976;11055 R000.0304;13452 R000.0303;13617 P003.0989;13820 P003.0980;14049 P003.0990;14325 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (258055) 67108864, degreeTerms% "02271 1;02274 -1;05337 -1;06633 -1;07545 -1;09087 -1;08830 -1;09317 -1;12119 -1;12234 -1;09963 -1;12721 -1;11055 -1;13452 -1;13617 -1;13820 -1;14049 -1;14325 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02271 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1668513) 67108864, degreeTerms% "02271 1;02273 -1;05832 -1;06778 -1;08830 -2;09317 -2;12119 -1;12234 -1;12756 -1;13016 -1;13617 -2;13820 -2;14049 -1;14325 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02273 P003.0966;05832 P003.1006;06778 P003.0971;08830 P003.0985;09317 P003.0972;08830 P003.0992;09317 P003.0973;12119 P003.0986;12234 P003.0974;12756 P003.1003;13016 P003.0979;13617 P003.0989;13820 P003.0980;13617 P003.0994;13820 P003.0981;14049 P003.0990;14325 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02271 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3940109) 67108864, degreeTerms% "02271 1;02272 -1;08653 -1;12444 -1;09963 -2;12721 -2;11055 -1;13452 -1;12756 -1;13016 -1;13617 -2;13820 -2;14049 -1;14325 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02272 P003.0966;08653 P003.0997;12444 P003.0975;09963 P003.0987;12721 P003.0976;09963 P003.0993;12721 P003.1002;11055 R000.0304;13452 R000.0303;12756 P003.1003;13016 P003.0979;13617 P003.0989;13820 P003.0980;13617 P003.0994;13820 P003.0981;14049 P003.0990;14325 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04637 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-4425059) 67108864, degreeTerms% "04637 1;04641 -1;16165 -1;16612 -2;17850 -1;16635 -1;17888 -2;21609 -1;21732 -2;22324 -4;22884 -2;22393 -2;23072 -4;23420 -2;23573 -1;23774 -2;23955 -1;23834 -1;24014 -2;24097 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04641 P003.0967;16165 R000.0237;16612 R000.0238;16612 R000.0239;17850 R000.0240;16635 R000.0241;17888 R000.0242;17888 R000.0243;21609 R000.0244;21732 R000.0245;22324 R000.0246;22324 R000.0247;22884 R000.0248;22393 R000.0249;23072 R000.0250;23072 R000.0251;23420 R000.0252;21732 R000.0253;22324 R000.0254;22324 R000.0255;22884 R000.0256;22393 R000.0257;23072 R000.0258;23072 R000.0259;23420 R000.0260;23573 R000.0261;23774 R000.0262;23774 R000.0263;23955 R000.0264;23834 R000.0265;24014 R000.0266;24014 R000.0267;24097 R000.0268"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.More.x4_635_0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03648
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03664

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04637 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1253479) 67108864, degreeTerms% "04637 1;04640 -1;16462 -1;16612 -1;17765 -1;17850 -1;17811 -1;17888 -1;21589 -1;21609 -1;22269 -2;22324 -2;22842 -2;22884 -2;23006 -2;23072 -2;23369 -2;23420 -2;23726 -1;23774 -1;23931 -1;23955 -1;23981 -1;24014 -1;24052 -1;24097 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04640 R000.0300;16462 R000.0269;16612 R000.0238;17765 R000.0270;17850 R000.0240;17811 R000.0271;17888 R000.0242;21589 R000.0272;21609 R000.0244;22269 R000.0273;22324 R000.0246;22842 R000.0274;22884 R000.0248;23006 R000.0275;23072 R000.0250;23369 R000.0276;23420 R000.0252;22269 R000.0277;22324 R000.0254;22842 R000.0278;22884 R000.0256;23006 R000.0279;23072 R000.0258;23369 R000.0280;23420 R000.0260;23726 R000.0281;23774 R000.0262;23931 R000.0282;23955 R000.0264;23981 R000.0283;24014 R000.0266;24052 R000.0284;24097 R000.0268"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.More.x4_635_1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (1253479) 67108864, degreeTerms% "04637 1;04640 -1;16462 -1;16612 -1;17765 -1;17850 -1;17811 -1;17888 -1;21589 -1;21609 -1;22269 -2;22324 -2;22842 -2;22884 -2;23006 -2;23072 -2;23369 -2;23420 -2;23726 -1;23774 -1;23931 -1;23955 -1;23981 -1;24014 -1;24052 -1;24097 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04637 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2462221) 33554432, degreeTerms% "04637 1;04639 -1;16479 -1;16635 -1;17811 -2;17888 -2;21589 -1;21609 -1;22354 -2;22393 -2;23006 -4;23072 -4;23369 -2;23420 -2;23800 -1;23834 -1;23981 -2;24014 -2;24052 -1;24097 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04639 P003.0967;16479 R000.0293;16635 R000.0241;17811 R000.0271;17888 R000.0242;17811 R000.0286;17888 R000.0243;21589 R000.0272;21609 R000.0244;22354 R000.0294;22393 R000.0249;23006 R000.0275;23072 R000.0250;23006 R000.0288;23072 R000.0251;23369 R000.0276;23420 R000.0252;22354 R000.0295;22393 R000.0257;23006 R000.0279;23072 R000.0258;23006 R000.0290;23072 R000.0259;23369 R000.0280;23420 R000.0260;23800 R000.0296;23834 R000.0265;23981 R000.0283;24014 R000.0266;23981 R000.0292;24014 R000.0267;24052 R000.0284;24097 R000.0268"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.DegreeTransfer.More.x4_635_3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04637 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-506815) 16777216, degreeTerms% "04637 1;04638 -1;21666 -1;21732 -1;22269 -2;22324 -2;22842 -1;22884 -1;22354 -1;22393 -1;23006 -2;23072 -2;23369 -1;23420 -1;23546 -1;23573 -1;23726 -2;23774 -2;23931 -1;23955 -1;23800 -1;23834 -1;23981 -2;24014 -2;24052 -1;24097 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04638 R000.0297;21666 R000.0298;21732 R000.0245;22269 R000.0273;22324 R000.0246;22269 R000.0287;22324 R000.0247;22842 R000.0274;22884 R000.0248;22354 R000.0294;22393 R000.0249;23006 R000.0275;23072 R000.0250;23006 R000.0288;23072 R000.0251;23369 R000.0276;23420 R000.0252;23546 R000.0299;23573 R000.0261;23726 R000.0281;23774 R000.0262;23726 R000.0291;23774 R000.0263;23931 R000.0282;23955 R000.0264;23800 R000.0296;23834 R000.0265;23981 R000.0283;24014 R000.0266;23981 R000.0292;24014 R000.0267;24052 R000.0284;24097 R000.0268"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.More.x4_635_4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-506815) 16777216, degreeTerms% "04637 1;04638 -1;21666 -1;21732 -1;22269 -2;22324 -2;22842 -1;22884 -1;22354 -1;22393 -1;23006 -2;23072 -2;23369 -1;23420 -1;23546 -1;23573 -1;23726 -2;23774 -2;23931 -1;23955 -1;23800 -1;23834 -1;23981 -2;24014 -2;24052 -1;24097 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00687 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-650699) 16777216, degreeTerms% "00687 1;00689 -1;02291 -1;03284 -1;03355 -2;03651 -2;03717 -1;03765 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00689 P001.0480;02291 P003.1012;03284 P000.0174;03355 P003.1013;03651 P000.0272;03355 P003.1014;03651 P003.1015;03717 P003.1016;03765 P003.1017"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00687 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2207999) 67108864, degreeTerms% "00687 1;00692 -1;02286 -1;03284 -1;03344 -2;03651 -2;03707 -1;03765 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00692 P001.0480;02286 P003.1018;03284 P000.0174;03344 P003.1019;03651 P000.0272;03344 P003.1020;03651 P003.1015;03707 P003.1021;03765 P003.1017"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00687 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-130937) 16777216, degreeTerms% "00687 1;00688 -1;02397 -1;03355 -1;03344 -1;03651 -1;03513 -1;03717 -1;03707 -1;03765 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00688 P001.0602;02397 P003.1022;03344 P003.1019;03355 P003.1013;03651 P000.0272;03513 P003.1023;03707 P003.1021;03717 P003.1016;03765 P003.1017"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-130937) 16777216, degreeTerms% "00687 1;00688 -1;02397 -1;03355 -1;03344 -1;03651 -1;03513 -1;03717 -1;03707 -1;03765 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02287 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-821749) 33554432, degreeTerms% "02287 1;02291 -1;04646 -1;06816 -1;06861 -2;09363 -2;09407 -1;12239 -1;12475 -1;13194 -1;13239 -2;14108 -2;14176 -1;14424 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02291 P003.1018;04646 P003.1024;06816 P003.1025;06861 P003.1026;09363 P003.1027;06861 P003.1028;09363 P003.1029;09407 P003.1030;12239 P003.1031;12475 P003.1032;13194 P003.1033;13239 P003.1034;14108 P003.1035;13239 P003.1036;14108 P003.1037;14176 P003.1038;14424 P003.1039"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02287 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-386271) 33554432, degreeTerms% "02287 1;02290 -1;05887 -1;06816 -1;08914 -2;09363 -2;12142 -1;12239 -1;13033 -1;13194 -1;13832 -2;14108 -2;14332 -1;14424 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02290 P003.1018;05887 P003.1060;06816 P003.1025;08914 P003.1041;09363 P003.1027;08914 P003.1042;09363 P003.1029;12142 P003.1043;12239 P003.1031;13033 P003.1044;13194 P003.1033;13832 P003.1045;14108 P003.1035;13832 P003.1046;14108 P003.1037;14332 P003.1047;14424 P003.1039"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02287 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-590895) 67108864, degreeTerms% "02287 1;02289 -1;05911 -1;06861 -1;08914 -1;09363 -1;08975 -1;09407 -1;12142 -1;12239 -1;13061 -1;13239 -1;13832 -1;14108 -1;13900 -1;14176 -1;14332 -1;14424 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02289 P003.1048;05911 P003.1049;06861 P003.1026;08914 P003.1041;09363 P003.1027;08975 P003.1050;09407 P003.1030;12142 P003.1043;12239 P003.1031;13061 P003.1051;13239 P003.1034;13832 P003.1045;14108 P003.1035;13900 P003.1052;14176 P003.1038;14332 P003.1047;14424 P003.1039"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-590895) 67108864, degreeTerms% "02287 1;02289 -1;05911 -1;06861 -1;08914 -1;09363 -1;08975 -1;09407 -1;12142 -1;12239 -1;13061 -1;13239 -1;13832 -1;14108 -1;13900 -1;14176 -1;14332 -1;14424 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02287 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1031231) 67108864, degreeTerms% "02287 1;02288 -1;11986 -1;12475 -1;13033 -1;13194 -1;13061 -2;13239 -2;13832 -2;14108 -2;13900 -1;14176 -1;14332 -1;14424 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02288 P003.1018;11986 P003.1053;12475 P003.1032;13033 P003.1044;13194 P003.1033;13061 P003.1051;13239 P003.1034;13832 P003.1045;14108 P003.1035;13061 P003.1054;13239 P003.1036;13832 P003.1046;14108 P003.1037;13900 P003.1052;14176 P003.1038;14332 P003.1047;14424 P003.1039"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04642 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-189877) 4194304, degreeTerms% "04642 1;04646 -1;16166 -1;16641 -1;16648 -2;17895 -2;17902 -1;21610 -1;21739 -2;22444 -2;22452 -4;23127 -4;23138 -2;23455 -2;23595 -1;23879 -1;23886 -2;24061 -2;24071 -1;24117 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04646 P003.1024;16166 R000.0309;16641 R000.0310;16648 R000.0311;17895 R000.0312;16648 R000.0313;17895 R000.0314;17902 R000.0315;21610 R000.0316;21739 R000.0317;22444 R000.0318;22452 R000.0319;23127 R001.0320;22452 R001.0321;23127 R001.0322;23138 R001.0323;23455 R001.0324;21739 R001.0325;22444 R001.0326;22452 R001.0327;23127 R001.0328;22452 R001.0329;23127 R001.0330;23138 R001.0331;23455 R001.0332;23595 R001.0333;23879 R001.0334;23886 R001.0335;24061 R001.0336;23886 R001.0337;24061 R001.0338;24071 R001.0339;24117 R001.0340"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04642 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-654755) 67108864, degreeTerms% "04642 1;04645 -1;16485 -1;16641 -1;17823 -2;17895 -2;21593 -1;21610 -1;22396 -2;22444 -2;23076 -4;23127 -4;23421 -2;23455 -2;23837 -1;23879 -1;24016 -2;24061 -2;24098 -1;24117 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04645 P003.1024;16485 R001.0341;16641 R000.0310;17823 R001.0342;17895 R000.0312;17823 R001.0343;17895 R000.0314;21593 R001.0344;21610 R000.0316;22396 R001.0345;22444 R000.0318;23076 R001.0346;23127 R001.0320;23076 R001.0347;23127 R001.0322;23421 R001.0348;23455 R001.0324;22396 R001.0349;22444 R001.0326;23076 R001.0350;23127 R001.0328;23076 R001.0351;23127 R001.0330;23421 R001.0352;23455 R001.0332;23837 R001.0353;23879 R001.0334;24016 R001.0354;24061 R001.0336;24016 R001.0355;24061 R001.0338;24098 R001.0356;24117 R001.0340"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03664
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03680

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04642 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-353413) 67108864, degreeTerms% "04642 1;04644 -1;16491 -1;16648 -1;17823 -1;17895 -1;17832 -1;17902 -1;21593 -1;21610 -1;22404 -2;22452 -2;23076 -2;23127 -2;23087 -2;23138 -2;23421 -2;23455 -2;23844 -1;23886 -1;24016 -1;24061 -1;24026 -1;24071 -1;24098 -1;24117 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04644 R001.0357;16491 R001.0358;16648 R000.0311;17823 R001.0342;17895 R000.0312;17832 R001.0359;17902 R000.0315;21593 R001.0344;21610 R000.0316;22404 R001.0360;22452 R000.0319;23076 R001.0346;23127 R001.0320;23087 R001.0361;23138 R001.0323;23421 R001.0348;23455 R001.0324;22404 R001.0362;22452 R001.0327;23076 R001.0350;23127 R001.0328;23087 R001.0363;23138 R001.0331;23421 R001.0352;23455 R001.0332;23844 R001.0364;23886 R001.0335;24016 R001.0354;24061 R001.0336;24026 R001.0365;24071 R001.0339;24098 R001.0356;24117 R001.0340"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-353413) 67108864, degreeTerms% "04642 1;04644 -1;16491 -1;16648 -1;17823 -1;17895 -1;17832 -1;17902 -1;21593 -1;21610 -1;22404 -2;22452 -2;23076 -2;23127 -2;23087 -2;23138 -2;23421 -2;23455 -2;23844 -1;23886 -1;24016 -1;24061 -1;24026 -1;24071 -1;24098 -1;24117 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04642 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-325907) 33554432, degreeTerms% "04642 1;04643 -1;21672 -1;21739 -1;22396 -1;22444 -1;22404 -2;22452 -2;23076 -2;23127 -2;23087 -1;23138 -1;23421 -1;23455 -1;23574 -1;23595 -1;23837 -1;23879 -1;23844 -2;23886 -2;24016 -2;24061 -2;24026 -1;24071 -1;24098 -1;24117 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04643 R001.0366;21672 R001.0367;21739 R000.0317;22396 R001.0345;22444 R000.0318;22404 R001.0360;22452 R000.0319;23076 R001.0346;23127 R001.0320;22404 R001.0368;22452 R001.0321;23076 R001.0347;23127 R001.0322;23087 R001.0361;23138 R001.0323;23421 R001.0348;23455 R001.0324;23574 R001.0369;23595 R001.0333;23837 R001.0353;23879 R001.0334;23844 R001.0364;23886 R001.0335;24016 R001.0354;24061 R001.0336;23844 R001.0370;23886 R001.0337;24016 R001.0355;24061 R001.0338;24026 R001.0365;24071 R001.0339;24098 R001.0356;24117 R001.0340"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-325907) 33554432, degreeTerms% "04642 1;04643 -1;21672 -1;21739 -1;22396 -1;22444 -1;22404 -2;22452 -2;23076 -2;23127 -2;23087 -1;23138 -1;23421 -1;23455 -1;23574 -1;23595 -1;23837 -1;23879 -1;23844 -2;23886 -2;24016 -2;24061 -2;24026 -1;24071 -1;24098 -1;24117 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00713 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-402453) 4194304, degreeTerms% "00713 1;00716 -1;02307 -1;03306 -2;03664 -1;03371 -1;03685 -2;03778 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00716 P001.0480;02307 P003.1018;03306 P000.0174;03306 P003.1019;03664 P000.0272;03371 P003.1020;03685 P003.1015;03685 P003.1021;03778 P003.1017"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00713 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1722221) 33554432, degreeTerms% "00713 1;00715 -1;02338 -1;03306 -1;03402 -1;03664 -1;03452 -1;03685 -1;03735 -1;03778 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00715 P003.1055;02338 P003.1012;03306 P000.0174;03402 P003.1013;03664 P000.0272;03452 P003.1014;03685 P003.1015;03735 P003.1016;03778 P003.1017"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1722221) 33554432, degreeTerms% "00713 1;00715 -1;02338 -1;03306 -1;03402 -1;03664 -1;03452 -1;03685 -1;03735 -1;03778 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00713 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2081017) 33554432, degreeTerms% "00713 1;00714 -1;02414 -1;03371 -1;03452 -2;03685 -2;03735 -1;03778 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00714 P001.0480;02414 P003.1056;03371 P003.1020;03452 P003.1014;03685 P003.1015;03452 P003.1023;03685 P003.1021;03735 P003.1016;03778 P003.1017"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02303 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1880815) 67108864, degreeTerms% "02303 1;02307 -1;04651 -1;06823 -2;09368 -1;06867 -1;09375 -2;12244 -1;12480 -1;13201 -2;14114 -1;13245 -1;14121 -2;14430 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02307 P003.1018;04651 P003.1024;06823 P003.1025;06823 P003.1026;09368 P003.1027;06867 P003.1028;09375 P003.1029;09375 P003.1030;12244 P003.1031;12480 P003.1032;13201 P003.1033;13201 P003.1034;14114 P003.1035;13245 P003.1036;14121 P003.1037;14121 P003.1038;14430 P003.1039"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02303 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-752551) 67108864, degreeTerms% "02303 1;02306 -1;05894 -1;06823 -1;08920 -1;09368 -1;08927 -1;09375 -1;12148 -1;12244 -1;13040 -1;13201 -1;13838 -1;14114 -1;13845 -1;14121 -1;14338 -1;14430 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02306 P003.1057;05894 P003.1040;06823 P003.1025;08920 P003.1041;09368 P003.1027;08927 P003.1042;09375 P003.1029;12148 P003.1043;12244 P003.1031;13040 P003.1058;13201 P003.1033;13838 P003.1045;14114 P003.1035;13845 P003.1046;14121 P003.1037;14338 P003.1047;14430 P003.1039"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-752551) 67108864, degreeTerms% "02303 1;02306 -1;05894 -1;06823 -1;08920 -1;09368 -1;08927 -1;09375 -1;12148 -1;12244 -1;13040 -1;13201 -1;13838 -1;14114 -1;13845 -1;14121 -1;14338 -1;14430 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02303 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-266621) 33554432, degreeTerms% "02303 1;02305 -1;05917 -1;06867 -1;08927 -2;09375 -2;12148 -1;12244 -1;13067 -1;13245 -1;13845 -2;14121 -2;14338 -1;14430 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02305 P003.1018;05917 P003.1059;06867 P003.1028;08927 P003.1042;09375 P003.1029;08927 P003.1050;09375 P003.1030;12148 P003.1043;12244 P003.1031;13067 P003.1054;13245 P003.1036;13845 P003.1046;14121 P003.1037;13845 P003.1052;14121 P003.1038;14338 P003.1047;14430 P003.1039"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02303 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-630821) 33554432, degreeTerms% "02303 1;02304 -1;11992 -1;12480 -1;13040 -2;13201 -2;13838 -1;14114 -1;13067 -1;13245 -1;13845 -2;14121 -2;14338 -1;14430 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02304 P003.1018;11992 P003.1053;12480 P003.1032;13040 P003.1058;13201 P003.1033;13040 P003.1051;13201 P003.1034;13838 P003.1045;14114 P003.1035;13067 P003.1054;13245 P003.1036;13845 P003.1046;14121 P003.1037;13845 P003.1052;14121 P003.1038;14338 P003.1047;14430 P003.1039"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04647 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1613183) 67108864, degreeTerms% "04647 1;04651 -1;16167 -1;16642 -2;17896 -1;16649 -1;17897 -2;21611 -1;21740 -2;22445 -4;23128 -2;22453 -2;23129 -4;23456 -2;23596 -1;23880 -2;24062 -1;23887 -1;24063 -2;24118 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04651 P003.1024;16167 R000.0309;16642 R000.0310;16642 R000.0311;17896 R000.0312;16649 R000.0313;17897 R000.0314;17897 R000.0315;21611 R000.0316;21740 R000.0317;22445 R000.0318;22445 R000.0319;23128 R001.0320;22453 R001.0321;23129 R001.0322;23129 R001.0323;23456 R001.0324;21740 R001.0325;22445 R001.0326;22445 R001.0327;23128 R001.0328;22453 R001.0329;23129 R001.0330;23129 R001.0331;23456 R001.0332;23596 R001.0333;23880 R001.0334;23880 R001.0335;24062 R001.0336;23887 R001.0337;24063 R001.0338;24063 R001.0339;24118 R001.0340"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04647 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (230141) 67108864, degreeTerms% "04647 1;04650 -1;16486 -1;16642 -1;17824 -1;17896 -1;17825 -1;17897 -1;21594 -1;21611 -1;22397 -2;22445 -2;23077 -2;23128 -2;23078 -2;23129 -2;23422 -2;23456 -2;23838 -1;23880 -1;24017 -1;24062 -1;24018 -1;24063 -1;24099 -1;24118 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04650 R001.0371;16486 R001.0341;16642 R000.0310;17824 R001.0342;17896 R000.0312;17825 R001.0343;17897 R000.0314;21594 R001.0344;21611 R000.0316;22397 R001.0345;22445 R000.0318;23077 R001.0346;23128 R001.0320;23078 R001.0347;23129 R001.0322;23422 R001.0348;23456 R001.0324;22397 R001.0349;22445 R001.0326;23077 R001.0350;23128 R001.0328;23078 R001.0351;23129 R001.0330;23422 R001.0352;23456 R001.0332;23838 R001.0353;23880 R001.0334;24017 R001.0354;24062 R001.0336;24018 R001.0355;24063 R001.0338;24099 R001.0356;24118 R001.0340"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (230141) 67108864, degreeTerms% "04647 1;04650 -1;16486 -1;16642 -1;17824 -1;17896 -1;17825 -1;17897 -1;21594 -1;21611 -1;22397 -2;22445 -2;23077 -2;23128 -2;23078 -2;23129 -2;23422 -2;23456 -2;23838 -1;23880 -1;24017 -1;24062 -1;24018 -1;24063 -1;24099 -1;24118 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03680
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03696

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04647 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-562511) 67108864, degreeTerms% "04647 1;04649 -1;16492 -1;16649 -1;17825 -2;17897 -2;21594 -1;21611 -1;22405 -2;22453 -2;23078 -4;23129 -4;23422 -2;23456 -2;23845 -1;23887 -1;24018 -2;24063 -2;24099 -1;24118 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04649 P003.1024;16492 R001.0372;16649 R000.0313;17825 R001.0343;17897 R000.0314;17825 R001.0359;17897 R000.0315;21594 R001.0344;21611 R000.0316;22405 R001.0368;22453 R001.0321;23078 R001.0347;23129 R001.0322;23078 R001.0361;23129 R001.0323;23422 R001.0348;23456 R001.0324;22405 R001.0373;22453 R001.0329;23078 R001.0351;23129 R001.0330;23078 R001.0363;23129 R001.0331;23422 R001.0352;23456 R001.0332;23845 R001.0370;23887 R001.0337;24018 R001.0355;24063 R001.0338;24018 R001.0365;24063 R001.0339;24099 R001.0356;24118 R001.0340"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04647 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-879289) 67108864, degreeTerms% "04647 1;04648 -1;21673 -1;21740 -1;22397 -2;22445 -2;23077 -1;23128 -1;22405 -1;22453 -1;23078 -2;23129 -2;23422 -1;23456 -1;23575 -1;23596 -1;23838 -2;23880 -2;24017 -1;24062 -1;23845 -1;23887 -1;24018 -2;24063 -2;24099 -1;24118 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04648 R001.0366;21673 R001.0367;21740 R000.0317;22397 R001.0345;22445 R000.0318;22397 R001.0360;22445 R000.0319;23077 R001.0346;23128 R001.0320;22405 R001.0368;22453 R001.0321;23078 R001.0347;23129 R001.0322;23078 R001.0361;23129 R001.0323;23422 R001.0348;23456 R001.0324;23575 R001.0369;23596 R001.0333;23838 R001.0353;23880 R001.0334;23838 R001.0364;23880 R001.0335;24017 R001.0354;24062 R001.0336;23845 R001.0370;23887 R001.0337;24018 R001.0355;24063 R001.0338;24018 R001.0365;24063 R001.0339;24099 R001.0356;24118 R001.0340"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-879289) 67108864, degreeTerms% "04647 1;04648 -1;21673 -1;21740 -1;22397 -2;22445 -2;23077 -1;23128 -1;22405 -1;22453 -1;23078 -2;23129 -2;23422 -1;23456 -1;23575 -1;23596 -1;23838 -2;23880 -2;24017 -1;24062 -1;23845 -1;23887 -1;24018 -2;24063 -2;24099 -1;24118 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02319 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1038809) 67108864, degreeTerms% "02319 1;02323 -1;04657 -1;06835 -1;06881 -2;09381 -2;09418 -1;12249 -1;12455 -1;13207 -1;13252 -2;14128 -2;14182 -1;14436 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02323 P003.1018;04657 P003.1024;06835 P003.1025;06881 P003.1026;09381 P003.1027;06881 P003.1028;09381 P003.1029;09418 P003.1030;12249 P003.1031;12455 P003.1032;13207 P003.1033;13252 P003.1034;14128 P003.1035;13252 P003.1036;14128 P003.1037;14182 P003.1038;14436 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02319 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1123551) 67108864, degreeTerms% "02319 1;02322 -1;05900 -1;06835 -1;08934 -2;09381 -2;12154 -1;12249 -1;13046 -1;13207 -1;13852 -2;14128 -2;14344 -1;14436 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02322 P003.1018;05900 P003.1040;06835 P003.1025;08934 P003.1041;09381 P003.1027;08934 P003.1042;09381 P003.1029;12154 P003.1043;12249 P003.1031;13046 P003.1058;13207 P003.1033;13852 P003.1045;14128 P003.1035;13852 P003.1046;14128 P003.1037;14344 P003.1047;14436 P003.1039"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02319 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-747441) 33554432, degreeTerms% "02319 1;02321 -1;05924 -1;06881 -1;08934 -1;09381 -1;08981 -1;09418 -1;12154 -1;12249 -1;13074 -1;13252 -1;13852 -1;14128 -1;13906 -1;14182 -1;14344 -1;14436 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02321 P003.1048;05924 P003.1049;06881 P003.1026;08934 P003.1041;09381 P003.1027;08981 P003.1050;09418 P003.1030;12154 P003.1043;12249 P003.1031;13074 P003.1051;13252 P003.1034;13852 P003.1045;14128 P003.1035;13906 P003.1052;14182 P003.1038;14344 P003.1047;14436 P003.1039"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-747441) 33554432, degreeTerms% "02319 1;02321 -1;05924 -1;06881 -1;08934 -1;09381 -1;08981 -1;09418 -1;12154 -1;12249 -1;13074 -1;13252 -1;13852 -1;14128 -1;13906 -1;14182 -1;14344 -1;14436 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02319 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1037815) 67108864, degreeTerms% "02319 1;02320 -1;11957 -1;12455 -1;13046 -1;13207 -1;13074 -2;13252 -2;13852 -2;14128 -2;13906 -1;14182 -1;14344 -1;14436 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02320 P003.1018;11957 P003.1053;12455 P003.1032;13046 P003.1058;13207 P003.1033;13074 P003.1051;13252 P003.1034;13852 P003.1045;14128 P003.1035;13074 P003.1054;13252 P003.1036;13852 P003.1046;14128 P003.1037;13906 P003.1052;14182 P003.1038;14344 P003.1047;14436 P003.1039"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04652 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-256291) 16777216, degreeTerms% "04652 1;04657 -1;16168 -1;16644 -1;16651 -2;17898 -2;17904 -1;21612 -1;21734 -1;22446 -1;22454 -2;23130 -2;23139 -1;23457 -1;21741 -1;22447 -1;22455 -2;23131 -2;23140 -1;23458 -1;23597 -1;23881 -1;23888 -2;24064 -2;24072 -1;24119 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04657 P003.1024;16168 R000.0309;16644 R000.0310;16651 R000.0311;17898 R000.0312;16651 R000.0313;17898 R000.0314;17904 R000.0315;21612 R000.0316;21734 R000.0317;22446 R000.0318;22454 R000.0319;23130 R001.0320;22454 R001.0321;23130 R001.0322;23139 R001.0323;23457 R001.0324;21741 R001.0325;22447 R001.0326;22455 R001.0327;23131 R001.0328;22455 R001.0329;23131 R001.0330;23140 R001.0331;23458 R001.0332;23597 R001.0333;23881 R001.0334;23888 R001.0335;24064 R001.0336;23888 R001.0337;24064 R001.0338;24072 R001.0339;24119 R001.0340"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04652 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (132495) 33554432, degreeTerms% "04652 1;04656 -1;16487 -1;16644 -1;17826 -2;17898 -2;21595 -1;21612 -1;22398 -1;22446 -1;23079 -2;23130 -2;23423 -1;23457 -1;22399 -1;22447 -1;23080 -2;23131 -2;23424 -1;23458 -1;23839 -1;23881 -1;24019 -2;24064 -2;24100 -1;24119 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04656 P003.1024;16487 R001.0341;16644 R000.0310;17826 R001.0342;17898 R000.0312;17826 R001.0343;17898 R000.0314;21595 R001.0344;21612 R000.0316;22398 R001.0345;22446 R000.0318;23079 R001.0346;23130 R001.0320;23079 R001.0347;23130 R001.0322;23423 R001.0348;23457 R001.0324;22399 R001.0349;22447 R001.0326;23080 R001.0350;23131 R001.0328;23080 R001.0351;23131 R001.0330;23424 R001.0352;23458 R001.0332;23839 R001.0353;23881 R001.0334;24019 R001.0354;24064 R001.0336;24019 R001.0355;24064 R001.0338;24100 R001.0356;24119 R001.0340"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04652 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (186133) 67108864, degreeTerms% "04652 1;04655 -1;16493 -1;16651 -1;17826 -1;17898 -1;17833 -1;17904 -1;21595 -1;21612 -1;22406 -1;22454 -1;23079 -1;23130 -1;23088 -1;23139 -1;23423 -1;23457 -1;22407 -1;22455 -1;23080 -1;23131 -1;23089 -1;23140 -1;23424 -1;23458 -1;23846 -1;23888 -1;24019 -1;24064 -1;24027 -1;24072 -1;24100 -1;24119 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04655 R001.0357;16493 R001.0358;16651 R000.0311;17826 R001.0342;17898 R000.0312;17833 R001.0359;17904 R000.0315;21595 R001.0344;21612 R000.0316;22406 R001.0360;22454 R000.0319;23079 R001.0346;23130 R001.0320;23088 R001.0361;23139 R001.0323;23423 R001.0348;23457 R001.0324;22407 R001.0362;22455 R001.0327;23080 R001.0350;23131 R001.0328;23089 R001.0363;23140 R001.0331;23424 R001.0352;23458 R001.0332;23846 R001.0364;23888 R001.0335;24019 R001.0354;24064 R001.0336;24027 R001.0365;24072 R001.0339;24100 R001.0356;24119 R001.0340"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (186133) 67108864, degreeTerms% "04652 1;04655 -1;16493 -1;16651 -1;17826 -1;17898 -1;17833 -1;17904 -1;21595 -1;21612 -1;22406 -1;22454 -1;23079 -1;23130 -1;23088 -1;23139 -1;23423 -1;23457 -1;22407 -1;22455 -1;23080 -1;23131 -1;23089 -1;23140 -1;23424 -1;23458 -1;23846 -1;23888 -1;24019 -1;24064 -1;24027 -1;24072 -1;24100 -1;24119 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04652 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-104911) 67108864, degreeTerms% "04652 1;04654 -1;21668 -1;21734 -1;22398 -1;22446 -1;22406 -2;22454 -2;23079 -2;23130 -2;23088 -1;23139 -1;23423 -1;23457 -1;23576 -1;23597 -1;23839 -1;23881 -1;23846 -2;23888 -2;24019 -2;24064 -2;24027 -1;24072 -1;24100 -1;24119 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04654 P003.1024;21668 R001.0367;21734 R000.0317;22398 R001.0345;22446 R000.0318;22406 R001.0360;22454 R000.0319;23079 R001.0346;23130 R001.0320;22406 R001.0368;22454 R001.0321;23079 R001.0347;23130 R001.0322;23088 R001.0361;23139 R001.0323;23423 R001.0348;23457 R001.0324;23576 R001.0369;23597 R001.0333;23839 R001.0353;23881 R001.0334;23846 R001.0364;23888 R001.0335;24019 R001.0354;24064 R001.0336;23846 R001.0370;23888 R001.0337;24019 R001.0355;24064 R001.0338;24027 R001.0365;24072 R001.0339;24100 R001.0356;24119 R001.0340"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04652 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (28531) 33554432, degreeTerms% "04652 1;04653 -1;21674 -1;21741 -1;22399 -1;22447 -1;22407 -2;22455 -2;23080 -2;23131 -2;23089 -1;23140 -1;23424 -1;23458 -1;23576 -1;23597 -1;23839 -1;23881 -1;23846 -2;23888 -2;24019 -2;24064 -2;24027 -1;24072 -1;24100 -1;24119 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04653 P003.1024;21674 R001.0374;21741 R001.0325;22399 R001.0349;22447 R001.0326;22407 R001.0362;22455 R001.0327;23080 R001.0350;23131 R001.0328;22407 R001.0373;22455 R001.0329;23080 R001.0351;23131 R001.0330;23089 R001.0363;23140 R001.0331;23424 R001.0352;23458 R001.0332;23576 R001.0369;23597 R001.0333;23839 R001.0353;23881 R001.0334;23846 R001.0364;23888 R001.0335;24019 R001.0354;24064 R001.0336;23846 R001.0370;23888 R001.0337;24019 R001.0355;24064 R001.0338;24027 R001.0365;24072 R001.0339;24100 R001.0356;24119 R001.0340"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00700 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2681895) 67108864, degreeTerms% "00700 1;00702 -1;02344 -1;03300 -1;03407 -1;03659 -1;03463 -1;03679 -1;03744 -1;03773 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00702 P001.0480;02344 P003.1022;03300 P003.1019;03407 P003.1013;03659 P000.0272;03463 P003.1023;03679 P003.1021;03744 P003.1016;03773 P003.1017"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00700 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-767391) 67108864, degreeTerms% "00700 1;00711 -1;02301 -1;03300 -1;03295 -1;03659 -1;03361 -1;03679 -1;03670 -1;03773 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00711 P001.0480;02301 P003.1018;03295 P000.0174;03300 P003.1019;03659 P000.0272;03361 P003.1020;03670 P003.1015;03679 P003.1021;03773 P003.1017"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03696
end
