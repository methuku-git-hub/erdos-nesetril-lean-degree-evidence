module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P004
public import ENReplay.DegreeTransfer.R001
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts2Part000
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import ENReplay.Keys.P012
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import ENReplay.Keys.P007
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03968

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04727 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-340623) 33554432, degreeTerms% "04727 1;04729 -1;16684 -1;16784 -1;17985 -1;18104 -1;21632 -1;21656 -1;21813 -1;21882 -1;18207 -1;18289 -1;22160 -2;22250 -2;24221 -1;24252 -1;24467 -1;24501 -1;24641 -1;24668 -1;24705 -1;24750 -1;24795 -1;24850 -1;24864 -1;24881 -1;24925 -2;24980 -2;25013 -1;25051 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04729 R001.0445;16684 R001.0438;16784 R001.0386;17985 R001.0416;18104 R001.0387;21632 R001.0431;21656 R001.0388;21813 R001.0417;21882 R001.0389;18207 R001.0439;18289 R001.0394;22160 R001.0420;22250 R001.0395;22160 R001.0433;22250 R001.0396;24221 R001.0421;24252 R001.0397;24467 R001.0440;24501 R001.0402;24641 R001.0424;24668 R001.0403;24705 R001.0435;24750 R001.0404;24795 R001.0425;24850 R001.0405;24864 R001.0441;24881 R001.0410;24925 R001.0428;24980 R001.0411;24925 R001.0437;24980 R001.0412;25013 R001.0429;25051 R001.0413"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04727 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-340623) 33554432, degreeTerms% "04727 1;04729 -1;16684 -1;16784 -1;21632 -1;21656 -1;17985 -1;18104 -1;21813 -1;21882 -1;18207 -1;18289 -1;22160 -2;22250 -2;24221 -1;24252 -1;24467 -1;24501 -1;24705 -1;24750 -1;24641 -1;24668 -1;24795 -1;24850 -1;24864 -1;24881 -1;24925 -2;24980 -2;25013 -1;25051 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04729 R001.0445;16684 R001.0438;16784 R001.0386;17985 R001.0416;18104 R001.0387;21632 R001.0431;21656 R001.0388;21813 R001.0417;21882 R001.0389;18207 R001.0439;18289 R001.0394;22160 R001.0420;22250 R001.0395;22160 R001.0433;22250 R001.0396;24221 R001.0421;24252 R001.0397;24467 R001.0440;24501 R001.0402;24641 R001.0424;24668 R001.0403;24705 R001.0435;24750 R001.0404;24795 R001.0425;24850 R001.0405;24864 R001.0441;24881 R001.0410;24925 R001.0428;24980 R001.0411;24925 R001.0437;24980 R001.0412;25013 R001.0429;25051 R001.0413"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04727 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-6110535) 67108864, degreeTerms% "04727 1;04728 -1;17918 -1;21762 -1;18080 -2;21855 -2;18840 -1;22498 -1;24467 -2;24501 -2;24641 -2;24668 -2;24705 -2;24750 -2;24795 -2;24850 -2;24864 -1;24881 -1;24925 -2;24980 -2;25013 -1;25051 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04728 R001.0445;17918 R001.0454;21762 R001.0398;18080 R001.0422;21855 R001.0399;18080 R001.0434;21855 R001.0400;18840 R001.0423;22498 R001.0401;24467 R001.0440;24501 R001.0402;24641 R001.0424;24668 R001.0403;24705 R001.0435;24750 R001.0404;24795 R001.0425;24850 R001.0405;24467 R001.0447;24501 R001.0406;24705 R001.0426;24750 R001.0407;24641 R001.0436;24668 R001.0408;24795 R001.0427;24850 R001.0409;24864 R001.0441;24881 R001.0410;24925 R001.0428;24980 R001.0411;24925 R001.0437;24980 R001.0412;25013 R001.0429;25051 R001.0413"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00256 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4155515) 33554432, degreeTerms% "00256 1;00262 -1;00854 -1;01266 -1;01403 -1;02196 -1;01927 -1;02191 -1;02766 -1;03080 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00262 P001.0464;00854 P001.0465;01266 P001.0453;01927 P001.0461;02191 P001.0455;01403 P001.0466;02196 P001.0457;02766 P001.0463;03080 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00256 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1684803) 33554432, degreeTerms% "00256 1;00266 -1;00849 -1;01266 -1;01932 -1;02196 -1;01394 -1;02191 -1;02754 -1;03080 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00266 P001.0451;00849 P001.0452;01266 P001.0453;01394 P001.0454;02191 P001.0455;01932 P001.0456;02196 P001.0457;02754 P001.0458;03080 P001.0459"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00256 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (5716117) 33554432, degreeTerms% "00256 1;00257 -1;01062 -1;01403 -1;01932 -1;02196 -1;02542 -1;02766 -1;02754 -1;03080 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00257 P001.0464;01062 P001.0474;01932 P001.0456;01403 P001.0466;02196 P001.0457;02542 P001.0476;02754 P001.0458;02766 P001.0463;03080 P001.0459"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00256 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-22613215) 33554432, degreeTerms% "00256 1;00259 -1;01058 -1;01927 -1;01394 -1;02191 -1;02542 -1;02766 -1;02754 -1;03080 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00259 P001.0464;01058 P001.0475;01394 P001.0454;01927 P001.0461;02191 P001.0455;02542 P001.0476;02754 P001.0458;02766 P001.0463;03080 P001.0459"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00840 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-446875) 16777216, degreeTerms% "00840 1;00855 -1;03824 -1;04044 -1;04825 -1;05356 -1;04110 -1;04614 -1;05639 -1;06580 -1;04803 -1;05326 -1;07183 -1;07553 -1;05610 -1;06544 -1;07701 -1;08055 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00855 P001.0452;03824 P004.1366;04044 P001.0502;04110 P001.0503;04614 P001.0504;04803 P001.0486;05326 P001.0488;05610 P001.0490;06544 P001.0492;04825 R001.0380;05356 P001.0506;05639 P001.0507;06580 P001.0508;07183 P001.0494;07553 P001.0496;07701 P001.0498;08055 P001.0500"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00840 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-313159) 16777216, degreeTerms% "00840 1;00850 -1;03894 -1;04044 -1;05053 -1;05356 -1;04526 -1;04614 -1;06328 -1;06580 -1;05031 -1;05326 -1;07463 -1;07553 -1;06292 -1;06544 -1;07855 -1;08055 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00850 P001.0452;03894 P001.0509;04044 P001.0502;04526 P001.0510;04614 P001.0504;05031 P001.0487;05326 P001.0488;06292 P001.0491;06544 P001.0492;05053 P001.0511;05356 P001.0506;06328 P001.0512;06580 P001.0508;07463 P001.0495;07553 P001.0496;07855 P001.0499;08055 P001.0500"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00840 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1489799) 67108864, degreeTerms% "00840 1;00841 -1;04736 -1;04825 -1;05053 -1;05356 -1;05462 -1;05639 -1;06328 -1;06580 -1;07065 -1;07183 -1;07463 -1;07553 -1;07617 -1;07701 -1;07855 -1;08055 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00841 P001.0452;04736 P001.0515;04825 R001.0380;05053 P001.0511;05356 P001.0506;05462 P001.0514;05639 P001.0507;06328 P001.0512;06580 P001.0508;07065 P001.0493;07183 P001.0494;07463 P001.0495;07553 P001.0496;07617 P001.0497;07701 P001.0498;07855 P001.0499;08055 P001.0500"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00840 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1529389) 67108864, degreeTerms% "00840 1;00846 -1;03936 -1;04110 -1;04526 -1;04614 -1;05462 -1;05639 -1;06328 -1;06580 -1;05436 -1;05610 -1;06292 -1;06544 -1;07617 -1;07701 -1;07855 -1;08055 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00846 P001.0452;03936 P001.0513;04110 P001.0503;04526 P001.0510;04614 P001.0504;05436 P001.0489;05610 P001.0490;06292 P001.0491;06544 P001.0492;05462 P001.0514;05639 P001.0507;06328 P001.0512;06580 P001.0508;07617 P001.0497;07701 P001.0498;07855 P001.0499;08055 P001.0500"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00840 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-7315031) 67108864, degreeTerms% "00840 1;00843 -1;04721 -1;04803 -1;05031 -1;05326 -1;07065 -1;07183 -1;07463 -1;07553 -1;05436 -1;05610 -1;06292 -1;06544 -1;07617 -1;07701 -1;07855 -1;08055 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00843 P001.0452;04721 P001.0485;04803 P001.0486;05031 P001.0487;05326 P001.0488;05436 P001.0489;05610 P001.0490;06292 P001.0491;06544 P001.0492;07065 P001.0493;07183 P001.0494;07463 P001.0495;07553 P001.0496;07617 P001.0497;07701 P001.0498;07855 P001.0499;08055 P001.0500"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04732 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-6790063) 67108864, degreeTerms% "04732 1;04738 -1;16183 -1;16714 -1;16715 -1;17956 -1;16786 -1;18106 -1;21657 -1;21884 -1;16785 -1;21659 -1;18108 -1;21887 -1;18291 -1;22255 -1;22252 -1;24255 -1;21760 -1;21841 -1;21850 -1;22495 -1;24505 -1;24670 -1;24751 -1;24851 -1;24504 -1;24752 -1;24671 -1;24852 -1;24883 -1;24981 -1;24982 -1;25052 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04738 R001.0381;16183 R001.0382;16714 R001.0383;16715 R001.0384;17956 R001.0385;16786 R001.0386;18106 R001.0387;21657 R001.0388;21884 R001.0389;16785 R001.0390;21659 R001.0391;18108 R001.0392;21887 R001.0393;18291 R001.0455;22255 R001.0395;22252 R001.0396;24255 R001.0397;21760 R001.0398;21841 R001.0399;21850 R001.0400;22495 R001.0401;24505 R001.0402;24670 R001.0403;24751 R001.0404;24851 R001.0405;24504 R001.0406;24752 R001.0407;24671 R001.0408;24852 R001.0409;24883 R001.0456;24981 R001.0411;24982 R001.0412;25052 R001.0413"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04732 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-953) 65536, degreeTerms% "04732 1;04737 -1;16222 -1;16714 -1;16873 -1;17956 -1;17986 -1;18106 -1;21814 -1;21884 -1;21634 -1;21659 -1;21817 -1;21887 -1;22165 -1;22255 -1;24224 -1;24255 -1;18071 -1;21841 -1;18839 -1;22495 -1;24643 -1;24670 -1;24796 -1;24851 -1;24707 -1;24752 -1;24797 -1;24852 -1;24926 -1;24981 -1;25014 -1;25052 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04737 R001.0381;16222 R001.0414;16714 R001.0383;16873 R001.0415;17956 R001.0385;17986 R001.0416;18106 R001.0387;21814 R001.0417;21884 R001.0389;21634 R001.0418;21659 R001.0391;21817 R001.0419;21887 R001.0393;22165 R001.0420;22255 R001.0395;24224 R001.0421;24255 R001.0397;18071 R001.0422;21841 R001.0399;18839 R001.0423;22495 R001.0401;24643 R001.0424;24670 R001.0403;24796 R001.0425;24851 R001.0405;24707 R001.0426;24752 R001.0407;24797 R001.0427;24852 R001.0409;24926 R001.0428;24981 R001.0411;25014 R001.0429;25052 R001.0413"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04732 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (401015) 16777216, degreeTerms% "04732 1;04736 -1;16228 -1;16715 -1;16873 -1;17956 -1;21633 -1;21657 -1;21814 -1;21884 -1;17988 -1;18108 -1;21817 -1;21887 -1;22162 -1;22252 -1;24224 -1;24255 -1;18078 -1;21850 -1;18839 -1;22495 -1;24706 -1;24751 -1;24796 -1;24851 -1;24644 -1;24671 -1;24797 -1;24852 -1;24927 -1;24982 -1;25014 -1;25052 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04736 R001.0381;16228 R001.0430;16715 R001.0384;16873 R001.0415;17956 R001.0385;21633 R001.0431;21657 R001.0388;21814 R001.0417;21884 R001.0389;17988 R001.0432;18108 R001.0392;21817 R001.0419;21887 R001.0393;22162 R001.0433;22252 R001.0396;24224 R001.0421;24255 R001.0397;18078 R001.0434;21850 R001.0400;18839 R001.0423;22495 R001.0401;24706 R001.0435;24751 R001.0404;24796 R001.0425;24851 R001.0405;24644 R001.0436;24671 R001.0408;24797 R001.0427;24852 R001.0409;24927 R001.0437;24982 R001.0412;25014 R001.0429;25052 R001.0413"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04732 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2480115) 67108864, degreeTerms% "04732 1;04735 -1;16687 -1;16786 -1;17986 -1;18106 -1;21633 -1;21657 -1;21814 -1;21884 -1;18209 -1;18291 -1;22165 -1;22255 -1;22162 -1;22252 -1;24224 -1;24255 -1;24472 -1;24505 -1;24643 -1;24670 -1;24706 -1;24751 -1;24796 -1;24851 -1;24866 -1;24883 -1;24926 -1;24981 -1;24927 -1;24982 -1;25014 -1;25052 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04735 R001.0381;16687 R001.0438;16786 R001.0386;17986 R001.0416;18106 R001.0387;21633 R001.0431;21657 R001.0388;21814 R001.0417;21884 R001.0389;18209 R001.0457;18291 R001.0455;22165 R001.0420;22255 R001.0395;22162 R001.0433;22252 R001.0396;24224 R001.0421;24255 R001.0397;24472 R001.0440;24505 R001.0402;24643 R001.0424;24670 R001.0403;24706 R001.0435;24751 R001.0404;24796 R001.0425;24851 R001.0405;24866 R001.0458;24883 R001.0456;24926 R001.0428;24981 R001.0411;24927 R001.0437;24982 R001.0412;25014 R001.0429;25052 R001.0413"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03968
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03984

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04732 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (152663) 2097152, degreeTerms% "04732 1;04734 -1;16685 -1;16785 -1;21634 -1;21659 -1;17988 -1;18108 -1;21817 -1;21887 -1;18209 -1;18291 -1;22165 -1;22255 -1;22162 -1;22252 -1;24224 -1;24255 -1;24470 -1;24504 -1;24707 -1;24752 -1;24644 -1;24671 -1;24797 -1;24852 -1;24866 -1;24883 -1;24926 -1;24981 -1;24927 -1;24982 -1;25014 -1;25052 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04734 R001.0381;16685 R001.0442;16785 R001.0390;21634 R001.0418;21659 R001.0391;17988 R001.0432;18108 R001.0392;21817 R001.0419;21887 R001.0393;18209 R001.0457;18291 R001.0455;22165 R001.0420;22255 R001.0395;22162 R001.0433;22252 R001.0396;24224 R001.0421;24255 R001.0397;24470 R001.0447;24504 R001.0406;24707 R001.0426;24752 R001.0407;24644 R001.0436;24671 R001.0408;24797 R001.0427;24852 R001.0409;24866 R001.0458;24883 R001.0456;24926 R001.0428;24981 R001.0411;24927 R001.0437;24982 R001.0412;25014 R001.0429;25052 R001.0413"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04732 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-422593) 16777216, degreeTerms% "04732 1;04733 -1;17921 -1;21760 -1;18071 -1;21841 -1;18078 -1;21850 -1;18839 -1;22495 -1;24472 -1;24505 -1;24643 -1;24670 -1;24706 -1;24751 -1;24796 -1;24851 -1;24470 -1;24504 -1;24707 -1;24752 -1;24644 -1;24671 -1;24797 -1;24852 -1;24866 -1;24883 -1;24926 -1;24981 -1;24927 -1;24982 -1;25014 -1;25052 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04733 R001.0381;17921 R001.0454;21760 R001.0398;18071 R001.0422;21841 R001.0399;18078 R001.0434;21850 R001.0400;18839 R001.0423;22495 R001.0401;24472 R001.0440;24505 R001.0402;24643 R001.0424;24670 R001.0403;24706 R001.0435;24751 R001.0404;24796 R001.0425;24851 R001.0405;24470 R001.0447;24504 R001.0406;24707 R001.0426;24752 R001.0407;24644 R001.0436;24671 R001.0408;24797 R001.0427;24852 R001.0409;24866 R001.0458;24883 R001.0456;24926 R001.0428;24981 R001.0411;24927 R001.0437;24982 R001.0412;25014 R001.0429;25052 R001.0413"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-12503719) 67108864, degreeTerms% "00001 1;00002 -1;00027 -1;00074 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00002 P001.0469;00027 P001.0470;00074 P001.0443"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1160419) 8388608, degreeTerms% "00001 1;00006 -1;00017 -1;00074 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00006 P001.0469;00017 P001.0442;00074 P001.0443"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00014 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4265115) 67108864, degreeTerms% "00014 1;00015 -1;00231 -1;00405 -1;00472 -1;00577 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00015 P001.0442;00231 P001.0450;00405 P001.0472;00472 P001.0446;00577 P001.0447"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00014 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-185343) 16777216, degreeTerms% "00014 1;00029 -1;00115 -1;00405 -1;00271 -1;00577 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00029 P001.0442;00115 P001.0471;00271 P001.0445;00405 P001.0472;00577 P001.0447"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00014 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-315033) 16777216, degreeTerms% "00014 1;00019 -1;00163 -1;00472 -1;00271 -1;00577 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00019 P001.0442;00163 P001.0444;00271 P001.0445;00472 P001.0446;00577 P001.0447"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00228 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (759123) 67108864, degreeTerms% "00228 1;00233 -1;00872 -1;01250 -1;01910 -1;02157 -1;01425 -1;02255 -1;02780 -1;03063 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00233 P001.0464;00872 P002.0641;01250 P001.0453;01910 P002.0640;02157 P001.0516;01425 P001.0466;02255 P001.0457;02780 P001.0517;03063 P001.0459"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00228 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (78509) 8388608, degreeTerms% "00228 1;00243 -1;00815 -1;01250 -1;01381 -1;02157 -1;01970 -1;02255 -1;02725 -1;03063 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00243 P001.0464;00815 P001.0452;01250 P001.0453;01381 P001.0518;02157 P001.0516;01970 P001.0456;02255 P001.0457;02725 P001.0458;03063 P001.0459"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00228 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-158995) 8388608, degreeTerms% "00228 1;00230 -1;01086 -1;01910 -1;01381 -1;02157 -1;02522 -1;02780 -1;02725 -1;03063 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00230 P001.0464;01086 P001.0460;01381 P001.0518;01910 P002.0640;02157 P001.0516;02522 P001.0467;02725 P001.0458;02780 P001.0517;03063 P001.0459"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00228 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (920441) 67108864, degreeTerms% "00228 1;00229 -1;01009 -1;01425 -1;01970 -1;02255 -1;02522 -1;02780 -1;02725 -1;03063 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00229 P001.0464;01009 P001.0474;01970 P001.0456;01425 P001.0466;02255 P001.0457;02522 P001.0467;02725 P001.0458;02780 P001.0517;03063 P001.0459"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01079 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2089243) 67108864, degreeTerms% "01079 1;01082 -1;04745 -1;05147 -1;05196 -1;05867 -1;07096 -1;08277 -1;08573 -1;08764 -1;07077 -1;08646 -1;08335 -1;08904 -1;09795 -1;10012 -1;10047 -1;10207 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01082 P001.0608;04745 P001.0633;05147 P001.0611;05196 P001.0626;05867 R001.0459;07096 P001.0634;08277 R001.0460;08573 P001.0628;08764 P001.0616;07077 P001.0635;08646 P001.0619;08335 R001.0461;08904 P001.0620;09795 P002.0647;10012 P001.0623;10047 P001.0632;10207 P001.0624"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01079 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (145183) 33554432, degreeTerms% "01079 1;01091 -1;03926 -1;05147 -1;04248 -1;05867 -1;05451 -1;08277 -1;06300 -1;08764 -1;06026 -1;08646 -1;06363 -1;08904 -1;09576 -1;10012 -1;09735 -1;10207 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01091 P001.0608;03926 P001.0609;04248 R001.0462;05147 P001.0611;05867 R001.0459;05451 P002.0646;06300 P001.0614;08277 R001.0460;08764 P001.0616;06026 P001.0617;06363 P001.0618;08646 P001.0619;08904 P001.0620;09576 P001.0621;09735 P001.0622;10012 P001.0623;10207 P001.0624"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01079 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1182773) 33554432, degreeTerms% "01079 1;01086 -1;03964 -1;05196 -1;04248 -1;05867 -1;06001 -1;08573 -1;06300 -1;08764 -1;05468 -1;08335 -1;06363 -1;08904 -1;09602 -1;10047 -1;09735 -1;10207 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01086 P001.0608;03964 P001.0625;04248 R001.0462;05196 P001.0626;05867 R001.0459;06001 P001.0627;06300 P001.0614;08573 P001.0628;08764 P001.0616;05468 P001.0629;06363 P001.0618;08335 R001.0461;08904 P001.0620;09602 P002.0642;09735 P001.0622;10047 P001.0632;10207 P001.0624"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01079 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1819231) 67108864, degreeTerms% "01079 1;01081 -1;04971 -1;07096 -1;05451 -1;08277 -1;06001 -1;08573 -1;06300 -1;08764 -1;09493 -1;09795 -1;09576 -1;10012 -1;09602 -1;10047 -1;09735 -1;10207 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01081 P001.0608;04971 P001.0637;05451 P002.0646;06001 P001.0627;06300 P001.0614;07096 P001.0634;08277 R001.0460;08573 P001.0628;08764 P001.0616;09493 P002.0643;09576 P001.0621;09602 P002.0642;09735 P001.0622;09795 P002.0647;10012 P001.0623;10047 P001.0632;10207 P001.0624"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01079 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (31765) 67108864, degreeTerms% "01079 1;01080 -1;04940 -1;07077 -1;06026 -1;08646 -1;05468 -1;08335 -1;06363 -1;08904 -1;09493 -1;09795 -1;09576 -1;10012 -1;09602 -1;10047 -1;09735 -1;10207 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01080 P001.0608;04940 P002.0644;06026 P001.0617;05468 P001.0629;06363 P001.0618;07077 P001.0635;08646 P001.0619;08335 R001.0461;08904 P001.0620;09493 P002.0643;09576 P001.0621;09602 P002.0642;09735 P001.0622;09795 P002.0647;10012 P001.0623;10047 P001.0632;10207 P001.0624"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows03984
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04000

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00225 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-34541) 8388608, degreeTerms% "00225 1;00231 -1;00871 -1;01248 -1;01424 -1;02254 -1;01908 -1;02155 -1;02779 -1;03061 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00231 P001.0464;00871 P001.0465;01248 P001.0453;01908 P001.0461;02155 P001.0516;01424 P001.0466;02254 P001.0457;02779 P001.0517;03061 P001.0459"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00225 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-519383) 33554432, degreeTerms% "00225 1;00241 -1;00812 -1;01248 -1;01969 -1;02254 -1;01375 -1;02155 -1;02720 -1;03061 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00241 P001.0464;00812 P001.0452;01248 P001.0453;01375 P001.0518;02155 P001.0516;01969 P001.0456;02254 P001.0457;02720 P001.0458;03061 P001.0459"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00225 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (4107581) 67108864, degreeTerms% "00225 1;00226 -1;01007 -1;01424 -1;01969 -1;02254 -1;02514 -1;02779 -1;02720 -1;03061 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00226 P001.0464;01007 P001.0474;01969 P001.0456;01424 P001.0466;02254 P001.0457;02514 P001.0467;02720 P001.0458;02779 P001.0517;03061 P001.0459"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00225 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-6066445) 67108864, degreeTerms% "00225 1;00228 -1;01079 -1;01908 -1;01375 -1;02155 -1;02514 -1;02779 -1;02720 -1;03061 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00228 P001.0464;01079 P001.0460;01375 P001.0518;01908 P001.0461;02155 P001.0516;02514 P001.0467;02720 P001.0458;02779 P001.0517;03061 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00861 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-241505) 16777216, degreeTerms% "00861 1;00872 -1;03830 -1;04063 -1;04837 -1;05391 -1;04117 -1;04632 -1;05681 -1;06650 -1;04835 -1;05389 -1;07210 -1;07560 -1;05680 -1;06649 -1;07708 -1;08062 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00872 P001.0452;03830 P004.1366;04063 P001.0502;04117 P001.0503;04632 P001.0504;04835 P001.0486;05389 P001.0488;05680 P001.0490;06649 P001.0492;04837 R001.0380;05391 P001.0506;05681 P001.0507;06650 P001.0508;07210 P001.0494;07560 P001.0496;07708 P001.0498;08062 P001.0500"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00861 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (5546691) 67108864, degreeTerms% "00861 1;00868 -1;03885 -1;04063 -1;05048 -1;05391 -1;04539 -1;04632 -1;06398 -1;06650 -1;05046 -1;05389 -1;07470 -1;07560 -1;06397 -1;06649 -1;07862 -1;08062 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00868 P001.0452;03885 P001.0519;04063 P001.0502;04539 P001.0510;04632 P001.0504;05046 P001.0520;05389 P001.0488;06397 P001.0491;06649 P001.0492;05048 P001.0521;05391 P001.0506;06398 P001.0512;06650 P001.0508;07470 P001.0495;07560 P001.0496;07862 P001.0499;08062 P001.0500"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00861 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (2478887) 67108864, degreeTerms% "00861 1;00862 -1;04743 -1;04837 -1;05048 -1;05391 -1;05481 -1;05681 -1;06398 -1;06650 -1;07092 -1;07210 -1;07470 -1;07560 -1;07624 -1;07708 -1;07862 -1;08062 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00862 P001.0452;04743 P001.0515;04837 R001.0380;05048 P001.0521;05391 P001.0506;05481 P001.0514;05681 P001.0507;06398 P001.0512;06650 P001.0508;07092 P001.0493;07210 P001.0494;07470 P001.0495;07560 P001.0496;07624 P001.0497;07708 P001.0498;07862 P001.0499;08062 P001.0500"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00861 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (634693) 16777216, degreeTerms% "00861 1;00865 -1;03950 -1;04117 -1;04539 -1;04632 -1;05481 -1;05681 -1;06398 -1;06650 -1;05479 -1;05680 -1;06397 -1;06649 -1;07624 -1;07708 -1;07862 -1;08062 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00865 P001.0452;03950 P001.0513;04117 P001.0503;04539 P001.0510;04632 P001.0504;05479 P001.0489;05680 P001.0490;06397 P001.0491;06649 P001.0492;05481 P001.0514;05681 P001.0507;06398 P001.0512;06650 P001.0508;07624 P001.0497;07708 P001.0498;07862 P001.0499;08062 P001.0500"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00861 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-8082767) 67108864, degreeTerms% "00861 1;00863 -1;04740 -1;04835 -1;05046 -1;05389 -1;07092 -1;07210 -1;07470 -1;07560 -1;05479 -1;05680 -1;06397 -1;06649 -1;07624 -1;07708 -1;07862 -1;08062 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00863 P001.0452;04740 P001.0522;04835 P001.0486;05046 P001.0520;05389 P001.0488;05479 P001.0489;05680 P001.0490;06397 P001.0491;06649 P001.0492;07092 P001.0493;07210 P001.0494;07470 P001.0495;07560 P001.0496;07624 P001.0497;07708 P001.0498;07862 P001.0499;08062 P001.0500"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04739 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-617187) 8388608, degreeTerms% "04739 1;04745 -1;16184 -1;16719 -1;16721 -1;17961 -1;16790 -1;18113 -1;21660 -1;21893 -1;16787 -1;21665 -1;18118 -1;21902 -1;18296 -1;22270 -1;22261 -1;24266 -1;21758 -1;21837 -1;21848 -1;22492 -1;24515 -1;24672 -1;24753 -1;24853 -1;24513 -1;24755 -1;24674 -1;24855 -1;24884 -1;24983 -1;24985 -1;25053 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04745 R001.0381;16184 R001.0382;16719 R001.0383;16721 R001.0384;17961 R001.0385;16790 R001.0386;18113 R001.0387;21660 R001.0388;21893 R001.0389;16787 R001.0390;21665 R001.0391;18118 R001.0392;21902 R001.0393;18296 R001.0455;22270 R001.0395;22261 R001.0396;24266 R001.0397;21758 R001.0398;21837 R001.0399;21848 R001.0400;22492 R001.0401;24515 R001.0402;24672 R001.0403;24753 R001.0404;24853 R001.0405;24513 R001.0406;24755 R001.0407;24674 R001.0408;24855 R001.0409;24884 R001.0456;24983 R001.0411;24985 R001.0412;25053 R001.0413"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04739 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1636105) 67108864, degreeTerms% "04739 1;04744 -1;16219 -1;16719 -1;16871 -1;17961 -1;17985 -1;18113 -1;21813 -1;21893 -1;21639 -1;21665 -1;21820 -1;21902 -1;22180 -1;22270 -1;24235 -1;24266 -1;18068 -1;21837 -1;18837 -1;22492 -1;24645 -1;24672 -1;24798 -1;24853 -1;24710 -1;24755 -1;24800 -1;24855 -1;24928 -1;24983 -1;25015 -1;25053 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04744 R001.0381;16219 R001.0414;16719 R001.0383;16871 R001.0415;17961 R001.0385;17985 R001.0449;18113 R001.0387;21813 R001.0450;21893 R001.0389;21639 R001.0418;21665 R001.0391;21820 R001.0463;21902 R001.0393;22180 R001.0420;22270 R001.0395;24235 R001.0421;24266 R001.0397;18068 R001.0422;21837 R001.0399;18837 R001.0423;22492 R001.0401;24645 R001.0424;24672 R001.0403;24798 R001.0425;24853 R001.0405;24710 R001.0426;24755 R001.0407;24800 R001.0427;24855 R001.0409;24928 R001.0428;24983 R001.0411;25015 R001.0429;25053 R001.0413"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04739 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (168331) 67108864, degreeTerms% "04739 1;04743 -1;16229 -1;16721 -1;16871 -1;17961 -1;21636 -1;21660 -1;21813 -1;21893 -1;17989 -1;18118 -1;21820 -1;21902 -1;22171 -1;22261 -1;24235 -1;24266 -1;18077 -1;21848 -1;18837 -1;22492 -1;24708 -1;24753 -1;24798 -1;24853 -1;24647 -1;24674 -1;24800 -1;24855 -1;24930 -1;24985 -1;25015 -1;25053 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04743 R001.0381;16229 R001.0430;16721 R001.0384;16871 R001.0415;17961 R001.0385;21636 R001.0431;21660 R001.0388;21813 R001.0450;21893 R001.0389;17989 R001.0464;18118 R001.0392;21820 R001.0463;21902 R001.0393;22171 R001.0433;22261 R001.0396;24235 R001.0421;24266 R001.0397;18077 R001.0434;21848 R001.0400;18837 R001.0423;22492 R001.0401;24708 R001.0435;24753 R001.0404;24798 R001.0425;24853 R001.0405;24647 R001.0436;24674 R001.0408;24800 R001.0427;24855 R001.0409;24930 R001.0437;24985 R001.0412;25015 R001.0429;25053 R001.0413"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04739 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (2934019) 67108864, degreeTerms% "04739 1;04742 -1;16693 -1;16790 -1;17985 -1;18113 -1;21636 -1;21660 -1;21813 -1;21893 -1;18214 -1;18296 -1;22180 -1;22270 -1;22171 -1;22261 -1;24235 -1;24266 -1;24479 -1;24515 -1;24645 -1;24672 -1;24708 -1;24753 -1;24798 -1;24853 -1;24867 -1;24884 -1;24928 -1;24983 -1;24930 -1;24985 -1;25015 -1;25053 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04742 R001.0381;16693 R001.0438;16790 R001.0386;17985 R001.0449;18113 R001.0387;21636 R001.0431;21660 R001.0388;21813 R001.0450;21893 R001.0389;18214 R001.0457;18296 R001.0455;22180 R001.0420;22270 R001.0395;22171 R001.0433;22261 R001.0396;24235 R001.0421;24266 R001.0397;24479 R001.0440;24515 R001.0402;24645 R001.0424;24672 R001.0403;24708 R001.0435;24753 R001.0404;24798 R001.0425;24853 R001.0405;24867 R001.0458;24884 R001.0456;24928 R001.0428;24983 R001.0411;24930 R001.0437;24985 R001.0412;25015 R001.0429;25053 R001.0413"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04739 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (7367443) 67108864, degreeTerms% "04739 1;04741 -1;16688 -1;16787 -1;21639 -1;21665 -1;17989 -1;18118 -1;21820 -1;21902 -1;18214 -1;18296 -1;22180 -1;22270 -1;22171 -1;22261 -1;24235 -1;24266 -1;24476 -1;24513 -1;24710 -1;24755 -1;24647 -1;24674 -1;24800 -1;24855 -1;24867 -1;24884 -1;24928 -1;24983 -1;24930 -1;24985 -1;25015 -1;25053 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04741 R001.0381;16688 R001.0442;16787 R001.0390;21639 R001.0418;21665 R001.0391;17989 R001.0464;18118 R001.0392;21820 R001.0463;21902 R001.0393;18214 R001.0457;18296 R001.0455;22180 R001.0420;22270 R001.0395;22171 R001.0433;22261 R001.0396;24235 R001.0421;24266 R001.0397;24476 R001.0447;24513 R001.0406;24710 R001.0426;24755 R001.0407;24647 R001.0436;24674 R001.0408;24800 R001.0427;24855 R001.0409;24867 R001.0458;24884 R001.0456;24928 R001.0428;24983 R001.0411;24930 R001.0437;24985 R001.0412;25015 R001.0429;25053 R001.0413"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04739 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-5350115) 33554432, degreeTerms% "04739 1;04740 -1;17922 -1;21758 -1;18068 -1;21837 -1;18077 -1;21848 -1;18837 -1;22492 -1;24479 -1;24515 -1;24645 -1;24672 -1;24708 -1;24753 -1;24798 -1;24853 -1;24476 -1;24513 -1;24710 -1;24755 -1;24647 -1;24674 -1;24800 -1;24855 -1;24867 -1;24884 -1;24928 -1;24983 -1;24930 -1;24985 -1;25015 -1;25053 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04740 R001.0381;17922 R001.0444;21758 R001.0398;18068 R001.0422;21837 R001.0399;18077 R001.0434;21848 R001.0400;18837 R001.0423;22492 R001.0401;24479 R001.0440;24515 R001.0402;24645 R001.0424;24672 R001.0403;24708 R001.0435;24753 R001.0404;24798 R001.0425;24853 R001.0405;24476 R001.0447;24513 R001.0406;24710 R001.0426;24755 R001.0407;24647 R001.0436;24674 R001.0408;24800 R001.0427;24855 R001.0409;24867 R001.0458;24884 R001.0456;24928 R001.0428;24983 R001.0411;24930 R001.0437;24985 R001.0412;25015 R001.0429;25053 R001.0413"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01098 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-349865) 2097152, degreeTerms% "01098 1;01100 -1;04750 -1;05161 -2;05872 -1;07090 -2;08294 -2;08592 -2;08799 -2;09798 -1;10026 -2;10213 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01100 P002.0645;04750 P001.0633;05161 P001.0611;05161 P001.0626;05872 R001.0459;07090 P001.0634;08294 R001.0460;08592 P001.0628;08799 P001.0616;07090 P001.0635;08592 P001.0619;08294 R001.0461;08799 P001.0620;09798 P002.0647;10026 P001.0623;10026 P001.0632;10213 P001.0624"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04000
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04016

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01098 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-712999) 16777216, degreeTerms% "01098 1;01104 -1;03946 -1;05161 -1;04253 -1;05872 -1;05456 -1;08294 -1;06314 -2;08799 -2;06007 -1;08592 -1;09588 -1;10026 -1;09741 -1;10213 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01104 P002.0645;03946 P001.0609;04253 R001.0462;05161 P001.0611;05872 R001.0459;05456 P002.0646;06314 P001.0614;08294 R001.0460;08799 P001.0616;06007 P001.0617;06314 P001.0618;08592 P001.0619;08799 P001.0620;09588 P001.0621;09741 P001.0622;10026 P001.0623;10213 P001.0624"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01098 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-712999) 16777216, degreeTerms% "01098 1;01104 -1;03946 -1;05161 -1;04253 -1;05872 -1;06007 -1;08592 -1;06314 -2;08799 -2;05456 -1;08294 -1;09588 -1;10026 -1;09741 -1;10213 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01104 P002.0645;03946 P001.0609;04253 R001.0462;05161 P001.0611;05872 R001.0459;05456 P002.0646;06314 P001.0614;08294 R001.0460;08799 P001.0616;06007 P001.0617;06314 P001.0618;08592 P001.0619;08799 P001.0620;09588 P001.0621;09741 P001.0622;10026 P001.0623;10213 P001.0624"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01098 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (2138491) 67108864, degreeTerms% "01098 1;01099 -1;04958 -1;07090 -1;05456 -1;08294 -1;06007 -1;08592 -1;06314 -1;08799 -1;09502 -1;09798 -1;09588 -2;10026 -2;09741 -1;10213 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01099 P002.0645;04958 P002.0649;05456 P002.0646;06007 P001.0627;06314 P001.0614;07090 P001.0634;08294 R001.0460;08592 P001.0628;08799 P001.0616;09502 P002.0643;09588 P001.0621;09588 P002.0642;09741 P001.0622;09798 P002.0647;10026 P001.0623;10026 P001.0632;10213 P001.0624"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01098 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (2138491) 67108864, degreeTerms% "01098 1;01099 -1;04958 -1;07090 -1;06007 -1;08592 -1;05456 -1;08294 -1;06314 -1;08799 -1;09502 -1;09798 -1;09588 -2;10026 -2;09741 -1;10213 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01099 P002.0645;04958 P002.0649;05456 P002.0646;06007 P001.0627;06314 P001.0614;07090 P001.0634;08294 R001.0460;08592 P001.0628;08799 P001.0616;09502 P002.0643;09588 P001.0621;09588 P002.0642;09741 P001.0622;09798 P002.0647;10026 P001.0623;10026 P001.0632;10213 P001.0624"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04746 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1000209) 8388608, degreeTerms% "04746 1;04750 -1;16185 -1;16720 -2;17962 -1;16789 -2;18115 -2;21662 -2;21896 -2;18297 -1;22264 -2;24267 -1;21759 -1;21839 -2;22493 -1;24514 -2;24673 -2;24754 -2;24854 -2;24885 -1;24984 -2;25054 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04750 R001.0445;16185 R001.0382;16720 R001.0383;16720 R001.0384;17962 R001.0385;16789 R001.0386;18115 R001.0387;21662 R001.0388;21896 R001.0389;16789 R001.0390;21662 R001.0391;18115 R001.0392;21896 R001.0393;18297 R001.0394;22264 R001.0395;22264 R001.0396;24267 R001.0397;21759 R001.0398;21839 R001.0399;21839 R001.0400;22493 R001.0401;24514 R001.0402;24673 R001.0403;24754 R001.0404;24854 R001.0405;24514 R001.0406;24754 R001.0407;24673 R001.0408;24854 R001.0409;24885 R001.0410;24984 R001.0411;24984 R001.0412;25054 R001.0413"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04746 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1609943) 16777216, degreeTerms% "04746 1;04749 -1;16223 -1;16720 -1;16872 -1;17962 -1;17987 -1;18115 -1;21816 -2;21896 -2;21637 -1;21662 -1;22174 -1;22264 -1;24236 -1;24267 -1;18070 -1;21839 -1;18838 -1;22493 -1;24646 -1;24673 -1;24799 -2;24854 -2;24709 -1;24754 -1;24929 -1;24984 -1;25016 -1;25054 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04749 R001.0445;16223 R001.0414;16720 R001.0383;16872 R001.0415;17962 R001.0385;17987 R001.0449;18115 R001.0387;21816 R001.0450;21896 R001.0389;21637 R001.0418;21662 R001.0391;21816 R001.0463;21896 R001.0393;22174 R001.0420;22264 R001.0395;24236 R001.0421;24267 R001.0397;18070 R001.0422;21839 R001.0399;18838 R001.0423;22493 R001.0401;24646 R001.0424;24673 R001.0403;24799 R001.0425;24854 R001.0405;24709 R001.0426;24754 R001.0407;24799 R001.0427;24854 R001.0409;24929 R001.0428;24984 R001.0411;25016 R001.0429;25054 R001.0413"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04746 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1609943) 16777216, degreeTerms% "04746 1;04749 -1;16223 -1;16720 -1;16872 -1;17962 -1;21637 -1;21662 -1;21816 -2;21896 -2;17987 -1;18115 -1;22174 -1;22264 -1;24236 -1;24267 -1;18070 -1;21839 -1;18838 -1;22493 -1;24709 -1;24754 -1;24799 -2;24854 -2;24646 -1;24673 -1;24929 -1;24984 -1;25016 -1;25054 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04749 R001.0445;16223 R001.0414;16720 R001.0383;16872 R001.0415;17962 R001.0385;17987 R001.0449;18115 R001.0387;21816 R001.0450;21896 R001.0389;21637 R001.0418;21662 R001.0391;21816 R001.0463;21896 R001.0393;22174 R001.0420;22264 R001.0395;24236 R001.0421;24267 R001.0397;18070 R001.0422;21839 R001.0399;18838 R001.0423;22493 R001.0401;24646 R001.0424;24673 R001.0403;24799 R001.0425;24854 R001.0405;24709 R001.0426;24754 R001.0407;24799 R001.0427;24854 R001.0409;24929 R001.0428;24984 R001.0411;25016 R001.0429;25054 R001.0413"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04746 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (4713275) 67108864, degreeTerms% "04746 1;04748 -1;16690 -1;16789 -1;17987 -1;18115 -1;21637 -1;21662 -1;21816 -1;21896 -1;18215 -1;18297 -1;22174 -2;22264 -2;24236 -1;24267 -1;24478 -1;24514 -1;24646 -1;24673 -1;24709 -1;24754 -1;24799 -1;24854 -1;24868 -1;24885 -1;24929 -2;24984 -2;25016 -1;25054 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04748 R001.0445;16690 R001.0438;16789 R001.0386;17987 R001.0449;18115 R001.0387;21637 R001.0431;21662 R001.0388;21816 R001.0450;21896 R001.0389;18215 R001.0439;18297 R001.0394;22174 R001.0420;22264 R001.0395;22174 R001.0433;22264 R001.0396;24236 R001.0421;24267 R001.0397;24478 R001.0440;24514 R001.0402;24646 R001.0424;24673 R001.0403;24709 R001.0435;24754 R001.0404;24799 R001.0425;24854 R001.0405;24868 R001.0441;24885 R001.0410;24929 R001.0428;24984 R001.0411;24929 R001.0437;24984 R001.0412;25016 R001.0429;25054 R001.0413"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04746 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (4713275) 67108864, degreeTerms% "04746 1;04748 -1;16690 -1;16789 -1;21637 -1;21662 -1;17987 -1;18115 -1;21816 -1;21896 -1;18215 -1;18297 -1;22174 -2;22264 -2;24236 -1;24267 -1;24478 -1;24514 -1;24709 -1;24754 -1;24646 -1;24673 -1;24799 -1;24854 -1;24868 -1;24885 -1;24929 -2;24984 -2;25016 -1;25054 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04748 R001.0445;16690 R001.0438;16789 R001.0386;17987 R001.0449;18115 R001.0387;21637 R001.0431;21662 R001.0388;21816 R001.0450;21896 R001.0389;18215 R001.0439;18297 R001.0394;22174 R001.0420;22264 R001.0395;22174 R001.0433;22264 R001.0396;24236 R001.0421;24267 R001.0397;24478 R001.0440;24514 R001.0402;24646 R001.0424;24673 R001.0403;24709 R001.0435;24754 R001.0404;24799 R001.0425;24854 R001.0405;24868 R001.0441;24885 R001.0410;24929 R001.0428;24984 R001.0411;24929 R001.0437;24984 R001.0412;25016 R001.0429;25054 R001.0413"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨659, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04746 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1226061) 67108864, degreeTerms% "04746 1;04747 -1;17923 -1;21759 -1;18070 -2;21839 -2;18838 -1;22493 -1;24478 -2;24514 -2;24646 -2;24673 -2;24709 -2;24754 -2;24799 -2;24854 -2;24868 -1;24885 -1;24929 -2;24984 -2;25016 -1;25054 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04747 R001.0445;17923 R001.0444;21759 R001.0398;18070 R001.0422;21839 R001.0399;18070 R001.0434;21839 R001.0400;18838 R001.0423;22493 R001.0401;24478 R001.0440;24514 R001.0402;24646 R001.0424;24673 R001.0403;24709 R001.0435;24754 R001.0404;24799 R001.0425;24854 R001.0405;24478 R001.0447;24514 R001.0406;24709 R001.0426;24754 R001.0407;24646 R001.0436;24673 R001.0408;24799 R001.0427;24854 R001.0409;24868 R001.0441;24885 R001.0410;24929 R001.0428;24984 R001.0411;24929 R001.0437;24984 R001.0412;25016 R001.0429;25054 R001.0413"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00412 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1220425) 33554432, degreeTerms% "00412 1;00419 -1;00954 -1;02434 -1;01632 -2;02941 -2;02369 -1;03476 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00419 P001.0481;00954 P001.0523;01632 P001.0524;01632 P001.0525;02369 P001.0526;02434 P001.0577;02941 P001.0528;02941 P001.0570;03476 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00412 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4752029) 67108864, degreeTerms% "00412 1;00413 -1;01846 -1;02434 -1;02637 -2;02941 -2;03230 -1;03476 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00413 P001.0481;01846 P001.0537;02434 P001.0577;02637 P001.0573;02941 P001.0528;02637 P001.0536;02941 P001.0570;03230 P001.0534;03476 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00412 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-703055) 16777216, degreeTerms% "00412 1;00415 -1;01254 -1;01632 -1;02637 -1;02941 -1;02161 -1;02369 -1;03230 -1;03476 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00415 P001.0571;01254 P001.0572;01632 P001.0524;02161 P001.0532;02369 P001.0526;02637 P001.0573;02941 P001.0528;03230 P001.0534;03476 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-703055) 16777216, degreeTerms% "00412 1;00415 -1;01254 -1;01632 -1;02637 -1;02941 -1;02161 -1;02369 -1;03230 -1;03476 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01839 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-159163) 16777216, degreeTerms% "01839 1;01842 -1;04756 -1;06073 -1;07134 -2;08661 -2;11946 -1;12023 -1;07251 -1;12377 -1;09910 -2;12677 -2;13110 -1;13322 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01842 P002.0921;04756 P002.0938;06073 P002.0923;07134 P002.0939;08661 P002.0925;07134 P002.0940;08661 P002.0927;11946 P002.0941;12023 P002.0929;07251 P002.0942;12377 P002.0931;09910 P002.0943;12677 P002.0933;09910 P002.0944;12677 P002.0935;13110 P002.0945;13322 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01839 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-272495) 33554432, degreeTerms% "01839 1;01846 -1;04495 -1;06073 -1;06211 -2;08661 -2;09091 -1;12023 -1;12321 -1;12377 -1;12547 -2;12677 -2;12963 -1;13322 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01846 P002.0921;04495 P002.0922;06073 P002.0923;06211 P002.0924;08661 P002.0925;06211 P002.0926;08661 P002.0927;09091 P002.0928;12023 P002.0929;12321 P002.0930;12377 P002.0931;12547 P002.0953;12677 P002.0933;12547 P002.0954;12677 P002.0935;12963 P002.0936;13322 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04016
end
