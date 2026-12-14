module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.R003
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703
public import ENReplay.Keys.P012
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P017
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06208

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05773 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1601075) 67108864, degreeTerms% "05773 1;05776 -1;18160 -1;18349 -1;19160 -1;19307 -1;22295 -1;22458 -1;23038 -1;23144 -1;25700 -1;25730 -1;26336 -1;26403 -1;26350 -1;26408 -1;27217 -1;27268 -1;27653 -1;27709 -1;27985 -1;28052 -1;28804 -1;28882 -1;29523 -1;29614 -1;29839 -1;29885 -1;30099 -1;30190 -1;30107 -1;30198 -1;30257 -1;30293 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05776 P000.0049;18160 P001.0423;18349 R003.1120;19160 P001.0401;19307 P001.0372;22295 P001.0416;22458 P001.0373;23038 P001.0402;23144 P001.0374;25700 P001.0424;25730 R003.1121;26336 P001.0405;26403 P001.0380;26350 P001.0418;26408 P001.0431;27217 P001.0406;27268 P001.0382;27653 P001.0425;27709 P001.0387;27985 P001.0409;28052 P001.0388;28804 P001.0420;28882 P001.0389;29523 P001.0410;29614 P001.0390;29839 P001.0426;29885 P001.0395;30099 P001.0413;30190 P001.0396;30107 P001.0422;30198 P001.0397;30257 P001.0414;30293 P001.0398"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05773 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1311705) 67108864, degreeTerms% "05773 1;05775 -1;18184 -1;18364 -1;22301 -1;22464 -1;19174 -1;19320 -1;23044 -1;23148 -1;25700 -1;25730 -1;26336 -1;26403 -1;26350 -1;26408 -1;27217 -1;27268 -1;27671 -1;27715 -1;28811 -1;28889 -1;28006 -1;28059 -1;29531 -1;29622 -1;29839 -1;29885 -1;30099 -1;30190 -1;30107 -1;30198 -1;30257 -1;30293 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05775 P000.0049;18184 P001.0427;18364 P001.0435;22301 P001.0403;22464 P001.0376;19174 P001.0417;19320 P001.0377;23044 P001.0404;23148 P001.0378;25700 P001.0424;25730 R003.1121;26336 P001.0405;26403 P001.0380;26350 P001.0418;26408 P001.0431;27217 P001.0406;27268 P001.0382;27671 P001.0428;27715 P001.0391;28811 P001.0411;28889 P001.0392;28006 P001.0421;28059 P001.0393;29531 P001.0412;29622 P001.0394;29839 P001.0426;29885 P001.0395;30099 P001.0413;30190 P001.0396;30107 P001.0422;30198 P001.0397;30257 P001.0414;30293 P001.0398"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05773 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-87669) 33554432, degreeTerms% "05773 1;05774 -1;24534 -1;24618 -1;24963 -1;25041 -1;24968 -1;25044 -1;27359 -1;27387 -1;27653 -1;27709 -1;27985 -1;28052 -1;28804 -1;28882 -1;29523 -1;29614 -1;27671 -1;27715 -1;28811 -1;28889 -1;28006 -1;28059 -1;29531 -1;29622 -1;29839 -1;29885 -1;30099 -1;30190 -1;30107 -1;30198 -1;30257 -1;30293 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05774 P000.0049;24534 P001.0429;24618 P001.0383;24963 P001.0407;25041 P001.0437;24968 P001.0419;25044 P001.0385;27359 P001.0408;27387 P001.0438;27653 P001.0425;27709 P001.0387;27985 P001.0409;28052 P001.0388;28804 P001.0420;28882 P001.0389;29523 P001.0410;29614 P001.0390;27671 P001.0428;27715 P001.0391;28811 P001.0411;28889 P001.0392;28006 P001.0421;28059 P001.0393;29531 P001.0412;29622 P001.0394;29839 P001.0426;29885 P001.0395;30099 P001.0413;30190 P001.0396;30107 P001.0422;30198 P001.0397;30257 P001.0414;30293 P001.0398"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05780 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-716735) 67108864, degreeTerms% "05780 1;05784 -1;16390 -1;17225 -2;18816 -1;18365 -2;19322 -2;22467 -2;23151 -2;25733 -1;26410 -2;27269 -1;24608 -1;25034 -2;27382 -1;27710 -2;28053 -2;28891 -2;29624 -2;29886 -1;30200 -2;30294 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05784 P000.0049;16390 P001.0367;17225 P001.0368;17225 P001.0369;18816 P001.0370;18365 P001.0371;19322 P001.0372;22467 P001.0373;23151 P001.0374;18365 P001.0375;22467 P001.0376;19322 P001.0377;23151 P001.0378;25733 R003.1121;26410 P001.0380;26410 P001.0431;27269 P001.0382;24608 P001.0383;25034 P001.0384;25034 P001.0385;27382 P001.0386;27710 P001.0387;28053 P001.0388;28891 P001.0389;29624 P001.0390;27710 P001.0432;28891 P001.0392;28053 P001.0433;29624 P001.0394;29886 P001.0395;30200 P001.0396;30200 P001.0397;30294 P001.0398"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05780 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1034771) 67108864, degreeTerms% "05780 1;05783 -1;16999 -1;17225 -1;18696 -1;18816 -1;19177 -1;19322 -1;23048 -2;23151 -2;22305 -1;22467 -1;26354 -1;26410 -1;27218 -1;27269 -1;24950 -1;25034 -1;27347 -1;27382 -1;27995 -1;28053 -1;29533 -2;29624 -2;28813 -1;28891 -1;30109 -1;30200 -1;30258 -1;30294 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05783 P001.0434;16999 P001.0399;17225 P001.0368;18696 P001.0400;18816 P001.0370;19177 P001.0401;19322 P001.0372;23048 P001.0402;23151 P001.0374;22305 P001.0403;22467 P001.0376;23048 P001.0404;23151 P001.0378;26354 P001.0405;26410 P001.0380;27218 P001.0406;27269 P001.0382;24950 P001.0407;25034 P001.0384;27347 P001.0408;27382 P001.0386;27995 P001.0409;28053 P001.0388;29533 P001.0410;29624 P001.0390;28813 P001.0411;28891 P001.0392;29533 P001.0412;29624 P001.0394;30109 P001.0413;30200 P001.0396;30258 P001.0414;30294 P001.0398"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05780 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1034771) 67108864, degreeTerms% "05780 1;05783 -1;16999 -1;17225 -1;18696 -1;18816 -1;22305 -1;22467 -1;23048 -2;23151 -2;19177 -1;19322 -1;26354 -1;26410 -1;27218 -1;27269 -1;24950 -1;25034 -1;27347 -1;27382 -1;28813 -1;28891 -1;29533 -2;29624 -2;27995 -1;28053 -1;30109 -1;30200 -1;30258 -1;30294 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05783 P001.0434;16999 P001.0399;17225 P001.0368;18696 P001.0400;18816 P001.0370;19177 P001.0401;19322 P001.0372;23048 P001.0402;23151 P001.0374;22305 P001.0403;22467 P001.0376;23048 P001.0404;23151 P001.0378;26354 P001.0405;26410 P001.0380;27218 P001.0406;27269 P001.0382;24950 P001.0407;25034 P001.0384;27347 P001.0408;27382 P001.0386;27995 P001.0409;28053 P001.0388;29533 P001.0410;29624 P001.0390;28813 P001.0411;28891 P001.0392;29533 P001.0412;29624 P001.0394;30109 P001.0413;30200 P001.0396;30258 P001.0414;30294 P001.0398"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05780 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-116571) 16777216, degreeTerms% "05780 1;05782 -1;18185 -1;18365 -1;19177 -1;19322 -1;22305 -1;22467 -1;23048 -1;23151 -1;25713 -1;25733 -1;26354 -2;26410 -2;27218 -1;27269 -1;27662 -1;27710 -1;27995 -1;28053 -1;28813 -1;28891 -1;29533 -1;29624 -1;29840 -1;29886 -1;30109 -2;30200 -2;30258 -1;30294 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05782 P001.0434;18185 P001.0423;18365 P001.0371;19177 P001.0401;19322 P001.0372;22305 P001.0416;22467 P001.0373;23048 P001.0402;23151 P001.0374;25713 P001.0424;25733 R003.1121;26354 P001.0405;26410 P001.0380;26354 P001.0418;26410 P001.0431;27218 P001.0406;27269 P001.0382;27662 P001.0425;27710 P001.0387;27995 P001.0409;28053 P001.0388;28813 P001.0420;28891 P001.0389;29533 P001.0410;29624 P001.0390;29840 P001.0426;29886 P001.0395;30109 P001.0413;30200 P001.0396;30109 P001.0422;30200 P001.0397;30258 P001.0414;30294 P001.0398"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05780 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-116571) 16777216, degreeTerms% "05780 1;05782 -1;18185 -1;18365 -1;22305 -1;22467 -1;19177 -1;19322 -1;23048 -1;23151 -1;25713 -1;25733 -1;26354 -2;26410 -2;27218 -1;27269 -1;27662 -1;27710 -1;28813 -1;28891 -1;27995 -1;28053 -1;29533 -1;29624 -1;29840 -1;29886 -1;30109 -2;30200 -2;30258 -1;30294 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05782 P001.0434;18185 P001.0423;18365 P001.0371;19177 P001.0401;19322 P001.0372;22305 P001.0416;22467 P001.0373;23048 P001.0402;23151 P001.0374;25713 P001.0424;25733 R003.1121;26354 P001.0405;26410 P001.0380;26354 P001.0418;26410 P001.0431;27218 P001.0406;27269 P001.0382;27662 P001.0425;27710 P001.0387;27995 P001.0409;28053 P001.0388;28813 P001.0420;28891 P001.0389;29533 P001.0410;29624 P001.0390;29840 P001.0426;29886 P001.0395;30109 P001.0413;30200 P001.0396;30109 P001.0422;30200 P001.0397;30258 P001.0414;30294 P001.0398"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05780 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-253875) 33554432, degreeTerms% "05780 1;05781 -1;24525 -1;24608 -1;24950 -2;25034 -2;27347 -1;27382 -1;27662 -2;27710 -2;27995 -2;28053 -2;28813 -2;28891 -2;29533 -2;29624 -2;29840 -1;29886 -1;30109 -2;30200 -2;30258 -1;30294 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05781 P000.0049;24525 P001.0429;24608 P001.0383;24950 P001.0407;25034 P001.0384;24950 P001.0419;25034 P001.0385;27347 P001.0408;27382 P001.0386;27662 P001.0425;27710 P001.0387;27995 P001.0409;28053 P001.0388;28813 P001.0420;28891 P001.0389;29533 P001.0410;29624 P001.0390;27662 P001.0428;27710 P001.0432;28813 P001.0411;28891 P001.0392;27995 P001.0421;28053 P001.0433;29533 P001.0412;29624 P001.0394;29840 P001.0426;29886 P001.0395;30109 P001.0413;30200 P001.0396;30109 P001.0422;30200 P001.0397;30258 P001.0414;30294 P001.0398"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05785 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-184047) 67108864, degreeTerms% "05785 1;05789 -1;16392 -1;17226 -2;18817 -1;18366 -2;19323 -2;22468 -2;23152 -2;25734 -1;26412 -2;27272 -1;24611 -1;25037 -2;27384 -1;27712 -2;28056 -2;28895 -2;29629 -2;29889 -1;30205 -2;30296 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05789 P000.0049;16392 P001.0367;17226 P001.0368;17226 P001.0369;18817 P001.0370;18366 P001.0371;19323 P001.0372;22468 P001.0373;23152 P001.0374;18366 P001.0375;22468 P001.0376;19323 P001.0377;23152 P001.0378;25734 P001.0430;26412 P001.0380;26412 P001.0431;27272 P001.0382;24611 P001.0383;25037 P001.0384;25037 P001.0385;27384 P001.0386;27712 P001.0387;28056 P001.0388;28895 P001.0389;29629 P001.0390;27712 P001.0432;28895 P001.0392;28056 P001.0433;29629 P001.0394;29889 P001.0395;30205 P001.0396;30205 P001.0397;30296 P001.0398"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05785 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-271477) 33554432, degreeTerms% "05785 1;05788 -1;17000 -1;17226 -1;18697 -1;18817 -1;19178 -1;19323 -1;23049 -2;23152 -2;22306 -1;22468 -1;26356 -1;26412 -1;27221 -1;27272 -1;24953 -1;25037 -1;27349 -1;27384 -1;27998 -1;28056 -1;29538 -2;29629 -2;28817 -1;28895 -1;30114 -1;30205 -1;30260 -1;30296 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05788 P001.0434;17000 P001.0399;17226 P001.0368;18697 P001.0400;18817 P001.0370;19178 P001.0401;19323 P001.0372;23049 P001.0402;23152 P001.0374;22306 P001.0403;22468 P001.0376;23049 P001.0404;23152 P001.0378;26356 P001.0405;26412 P001.0380;27221 P001.0406;27272 P001.0382;24953 P001.0407;25037 P001.0384;27349 P001.0408;27384 P001.0386;27998 P001.0409;28056 P001.0388;29538 P001.0410;29629 P001.0390;28817 P001.0411;28895 P001.0392;29538 P001.0412;29629 P001.0394;30114 P001.0413;30205 P001.0396;30260 P001.0414;30296 P001.0398"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05785 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-271477) 33554432, degreeTerms% "05785 1;05788 -1;17000 -1;17226 -1;18697 -1;18817 -1;22306 -1;22468 -1;23049 -2;23152 -2;19178 -1;19323 -1;26356 -1;26412 -1;27221 -1;27272 -1;24953 -1;25037 -1;27349 -1;27384 -1;28817 -1;28895 -1;29538 -2;29629 -2;27998 -1;28056 -1;30114 -1;30205 -1;30260 -1;30296 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05788 P001.0434;17000 P001.0399;17226 P001.0368;18697 P001.0400;18817 P001.0370;19178 P001.0401;19323 P001.0372;23049 P001.0402;23152 P001.0374;22306 P001.0403;22468 P001.0376;23049 P001.0404;23152 P001.0378;26356 P001.0405;26412 P001.0380;27221 P001.0406;27272 P001.0382;24953 P001.0407;25037 P001.0384;27349 P001.0408;27384 P001.0386;27998 P001.0409;28056 P001.0388;29538 P001.0410;29629 P001.0390;28817 P001.0411;28895 P001.0392;29538 P001.0412;29629 P001.0394;30114 P001.0413;30205 P001.0396;30260 P001.0414;30296 P001.0398"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05785 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3332009) 67108864, degreeTerms% "05785 1;05787 -1;18188 -1;18366 -1;19178 -1;19323 -1;22306 -1;22468 -1;23049 -1;23152 -1;25716 -1;25734 -1;26356 -2;26412 -2;27221 -1;27272 -1;27664 -1;27712 -1;27998 -1;28056 -1;28817 -1;28895 -1;29538 -1;29629 -1;29843 -1;29889 -1;30114 -2;30205 -2;30260 -1;30296 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05787 P001.0434;18188 P001.0423;18366 P001.0371;19178 P001.0401;19323 P001.0372;22306 P001.0416;22468 P001.0373;23049 P001.0402;23152 P001.0374;25716 P001.0424;25734 P001.0430;26356 P001.0405;26412 P001.0380;26356 P001.0418;26412 P001.0431;27221 P001.0406;27272 P001.0382;27664 P001.0425;27712 P001.0387;27998 P001.0409;28056 P001.0388;28817 P001.0420;28895 P001.0389;29538 P001.0410;29629 P001.0390;29843 P001.0426;29889 P001.0395;30114 P001.0413;30205 P001.0396;30114 P001.0422;30205 P001.0397;30260 P001.0414;30296 P001.0398"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05785 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3332009) 67108864, degreeTerms% "05785 1;05787 -1;18188 -1;18366 -1;22306 -1;22468 -1;19178 -1;19323 -1;23049 -1;23152 -1;25716 -1;25734 -1;26356 -2;26412 -2;27221 -1;27272 -1;27664 -1;27712 -1;28817 -1;28895 -1;27998 -1;28056 -1;29538 -1;29629 -1;29843 -1;29889 -1;30114 -2;30205 -2;30260 -1;30296 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05787 P001.0434;18188 P001.0423;18366 P001.0371;19178 P001.0401;19323 P001.0372;22306 P001.0416;22468 P001.0373;23049 P001.0402;23152 P001.0374;25716 P001.0424;25734 P001.0430;26356 P001.0405;26412 P001.0380;26356 P001.0418;26412 P001.0431;27221 P001.0406;27272 P001.0382;27664 P001.0425;27712 P001.0387;27998 P001.0409;28056 P001.0388;28817 P001.0420;28895 P001.0389;29538 P001.0410;29629 P001.0390;29843 P001.0426;29889 P001.0395;30114 P001.0413;30205 P001.0396;30114 P001.0422;30205 P001.0397;30260 P001.0414;30296 P001.0398"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05785 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (154433) 67108864, degreeTerms% "05785 1;05786 -1;24527 -1;24611 -1;24953 -2;25037 -2;27349 -1;27384 -1;27664 -2;27712 -2;27998 -2;28056 -2;28817 -2;28895 -2;29538 -2;29629 -2;29843 -1;29889 -1;30114 -2;30205 -2;30260 -1;30296 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05786 P000.0049;24527 P001.0429;24611 P001.0383;24953 P001.0407;25037 P001.0384;24953 P001.0419;25037 P001.0385;27349 P001.0408;27384 P001.0386;27664 P001.0425;27712 P001.0387;27998 P001.0409;28056 P001.0388;28817 P001.0420;28895 P001.0389;29538 P001.0410;29629 P001.0390;27664 P001.0428;27712 P001.0432;28817 P001.0411;28895 P001.0392;27998 P001.0421;28056 P001.0433;29538 P001.0412;29629 P001.0394;29843 P001.0426;29889 P001.0395;30114 P001.0413;30205 P001.0396;30114 P001.0422;30205 P001.0397;30260 P001.0414;30296 P001.0398"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05790 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1427695) 67108864, degreeTerms% "05790 1;05796 -1;16393 -1;17227 -1;17228 -1;18819 -1;18367 -1;19324 -1;22469 -1;23153 -1;18366 -1;22470 -1;19325 -1;23155 -1;25734 -1;26413 -1;26414 -1;27273 -1;24612 -1;25039 -1;25040 -1;27386 -1;27713 -1;28057 -1;28896 -1;29630 -1;27716 -1;28897 -1;28060 -1;29631 -1;29890 -1;30206 -1;30207 -1;30297 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05796 P000.0049;16393 P001.0367;17227 P001.0368;17228 P001.0369;18819 P001.0370;18367 P001.0371;19324 P001.0372;22469 P001.0373;23153 P001.0374;18366 P001.0435;22470 P001.0376;19325 P001.0377;23155 P001.0378;25734 P001.0439;26413 P001.0380;26414 P001.0431;27273 P001.0382;24612 P001.0383;25039 P001.0384;25040 P001.0385;27386 P001.0386;27713 P001.0387;28057 P001.0388;28896 P001.0389;29630 P001.0390;27716 P001.0432;28897 P001.0392;28060 P001.0433;29631 P001.0394;29890 P001.0395;30206 P001.0396;30207 P001.0397;30297 P001.0398"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06208
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06224

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05790 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-408227) 16777216, degreeTerms% "05790 1;05795 -1;17001 -1;17227 -1;18699 -1;18819 -1;19180 -1;19324 -1;23051 -1;23153 -1;22308 -1;22470 -1;23053 -1;23155 -1;26357 -1;26413 -1;27222 -1;27273 -1;24955 -1;25039 -1;27351 -1;27386 -1;27999 -1;28057 -1;29539 -1;29630 -1;28819 -1;28897 -1;29540 -1;29631 -1;30115 -1;30206 -1;30261 -1;30297 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05795 P000.0049;17001 P001.0399;17227 P001.0368;18699 P001.0400;18819 P001.0370;19180 P001.0401;19324 P001.0372;23051 P001.0402;23153 P001.0374;22308 P001.0403;22470 P001.0376;23053 P001.0404;23155 P001.0378;26357 P001.0405;26413 P001.0380;27222 P001.0406;27273 P001.0382;24955 P001.0407;25039 P001.0384;27351 P001.0408;27386 P001.0386;27999 P001.0409;28057 P001.0388;29539 P001.0410;29630 P001.0390;28819 P001.0411;28897 P001.0392;29540 P001.0412;29631 P001.0394;30115 P001.0413;30206 P001.0396;30261 P001.0414;30297 P001.0398"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05790 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-487821) 33554432, degreeTerms% "05790 1;05794 -1;17003 -1;17228 -1;18699 -1;18819 -1;22307 -1;22469 -1;23051 -1;23153 -1;19181 -1;19325 -1;23053 -1;23155 -1;26360 -1;26414 -1;27222 -1;27273 -1;24956 -1;25040 -1;27351 -1;27386 -1;28818 -1;28896 -1;29539 -1;29630 -1;28002 -1;28060 -1;29540 -1;29631 -1;30116 -1;30207 -1;30261 -1;30297 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05794 P000.0049;17003 P001.0415;17228 P001.0369;18699 P001.0400;18819 P001.0370;22307 P001.0416;22469 P001.0373;23051 P001.0402;23153 P001.0374;19181 P001.0417;19325 P001.0377;23053 P001.0404;23155 P001.0378;26360 P001.0418;26414 P001.0431;27222 P001.0406;27273 P001.0382;24956 P001.0419;25040 P001.0385;27351 P001.0408;27386 P001.0386;28818 P001.0420;28896 P001.0389;29539 P001.0410;29630 P001.0390;28002 P001.0421;28060 P001.0433;29540 P001.0412;29631 P001.0394;30116 P001.0422;30207 P001.0397;30261 P001.0414;30297 P001.0398"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05790 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2512693) 33554432, degreeTerms% "05790 1;05793 -1;18189 -1;18367 -1;19180 -1;19324 -1;22307 -1;22469 -1;23051 -1;23153 -1;25714 -1;25734 -1;26357 -1;26413 -1;26360 -1;26414 -1;27222 -1;27273 -1;27665 -1;27713 -1;27999 -1;28057 -1;28818 -1;28896 -1;29539 -1;29630 -1;29844 -1;29890 -1;30115 -1;30206 -1;30116 -1;30207 -1;30261 -1;30297 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05793 P000.0049;18189 P001.0423;18367 P001.0371;19180 P001.0401;19324 P001.0372;22307 P001.0416;22469 P001.0373;23051 P001.0402;23153 P001.0374;25714 P001.0440;25734 P001.0439;26357 P001.0405;26413 P001.0380;26360 P001.0418;26414 P001.0431;27222 P001.0406;27273 P001.0382;27665 P001.0425;27713 P001.0387;27999 P001.0409;28057 P001.0388;28818 P001.0420;28896 P001.0389;29539 P001.0410;29630 P001.0390;29844 P001.0426;29890 P001.0395;30115 P001.0413;30206 P001.0396;30116 P001.0422;30207 P001.0397;30261 P001.0414;30297 P001.0398"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05790 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1043467) 33554432, degreeTerms% "05790 1;05792 -1;18186 -1;18366 -1;22308 -1;22470 -1;19181 -1;19325 -1;23053 -1;23155 -1;25714 -1;25734 -1;26357 -1;26413 -1;26360 -1;26414 -1;27222 -1;27273 -1;27668 -1;27716 -1;28819 -1;28897 -1;28002 -1;28060 -1;29540 -1;29631 -1;29844 -1;29890 -1;30115 -1;30206 -1;30116 -1;30207 -1;30261 -1;30297 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05792 P000.0049;18186 P001.0427;18366 P001.0435;22308 P001.0403;22470 P001.0376;19181 P001.0417;19325 P001.0377;23053 P001.0404;23155 P001.0378;25714 P001.0440;25734 P001.0439;26357 P001.0405;26413 P001.0380;26360 P001.0418;26414 P001.0431;27222 P001.0406;27273 P001.0382;27668 P001.0428;27716 P001.0432;28819 P001.0411;28897 P001.0392;28002 P001.0421;28060 P001.0433;29540 P001.0412;29631 P001.0394;29844 P001.0426;29890 P001.0395;30115 P001.0413;30206 P001.0396;30116 P001.0422;30207 P001.0397;30261 P001.0414;30297 P001.0398"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05790 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-181985) 8388608, degreeTerms% "05790 1;05791 -1;24528 -1;24612 -1;24955 -1;25039 -1;24956 -1;25040 -1;27351 -1;27386 -1;27665 -1;27713 -1;27999 -1;28057 -1;28818 -1;28896 -1;29539 -1;29630 -1;27668 -1;27716 -1;28819 -1;28897 -1;28002 -1;28060 -1;29540 -1;29631 -1;29844 -1;29890 -1;30115 -1;30206 -1;30116 -1;30207 -1;30261 -1;30297 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05791 P000.0049;24528 P001.0429;24612 P001.0383;24955 P001.0407;25039 P001.0384;24956 P001.0419;25040 P001.0385;27351 P001.0408;27386 P001.0386;27665 P001.0425;27713 P001.0387;27999 P001.0409;28057 P001.0388;28818 P001.0420;28896 P001.0389;29539 P001.0410;29630 P001.0390;27668 P001.0428;27716 P001.0432;28819 P001.0411;28897 P001.0392;28002 P001.0421;28060 P001.0433;29540 P001.0412;29631 P001.0394;29844 P001.0426;29890 P001.0395;30115 P001.0413;30206 P001.0396;30116 P001.0422;30207 P001.0397;30261 P001.0414;30297 P001.0398"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03030 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-664801) 67108864, degreeTerms% "03030 1;03033 -1;05801 -1;08027 -2;10876 -1;10184 -2;11427 -2;13324 -2;14247 -2;14638 -1;15075 -2;15405 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03033 P000.0080;05801 P000.0049;08027 P000.0050;08027 P000.0051;10876 P000.0052;10184 P000.0053;11427 P000.0054;13324 P000.0055;14247 P000.0056;10184 P000.0057;13324 P000.0058;11427 P000.0059;14247 P000.0060;14638 P000.0081;15075 P000.0062;15075 P000.0082;15405 R003.1124"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03030 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-123421) 16777216, degreeTerms% "03030 1;03032 -1;06464 -1;08027 -1;10219 -1;10876 -1;10479 -1;11427 -1;13666 -2;14247 -2;12675 -1;13324 -1;14831 -1;15075 -1;15243 -1;15405 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03032 P000.0080;06464 P000.0065;08027 P000.0050;10219 P000.0097;10876 P000.0052;10479 P000.0067;11427 P000.0054;13666 P000.0088;14247 P000.0056;12675 P000.0089;13324 P000.0058;13666 P000.0094;14247 P000.0060;14831 P000.0090;15075 P000.0062;15243 R003.1125;15405 R003.1124"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03030 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-123421) 16777216, degreeTerms% "03030 1;03032 -1;06464 -1;08027 -1;10219 -1;10876 -1;12675 -1;13324 -1;13666 -2;14247 -2;10479 -1;11427 -1;14831 -1;15075 -1;15243 -1;15405 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03032 P000.0080;06464 P000.0065;08027 P000.0050;10219 P000.0097;10876 P000.0052;10479 P000.0067;11427 P000.0054;13666 P000.0088;14247 P000.0056;12675 P000.0089;13324 P000.0058;13666 P000.0094;14247 P000.0060;14831 P000.0090;15075 P000.0062;15243 R003.1125;15405 R003.1124"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03030 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-628943) 67108864, degreeTerms% "03030 1;03031 -1;08892 -1;10184 -1;10479 -1;11427 -1;12675 -1;13324 -1;13666 -1;14247 -1;13621 -1;14638 -1;14831 -2;15075 -2;15243 -1;15405 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03031 P000.0080;08892 P000.0077;10184 P000.0053;10479 P000.0067;11427 P000.0054;12675 P000.0095;13324 P000.0055;13666 P000.0088;14247 P000.0056;13621 P000.0078;14638 P000.0081;14831 P000.0090;15075 P000.0062;14831 P000.0096;15075 P000.0082;15243 R003.1125;15405 R003.1124"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03030 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-628943) 67108864, degreeTerms% "03030 1;03031 -1;08892 -1;10184 -1;12675 -1;13324 -1;10479 -1;11427 -1;13666 -1;14247 -1;13621 -1;14638 -1;14831 -2;15075 -2;15243 -1;15405 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03031 P000.0080;08892 P000.0077;10184 P000.0053;10479 P000.0067;11427 P000.0054;12675 P000.0095;13324 P000.0055;13666 P000.0088;14247 P000.0056;13621 P000.0078;14638 P000.0081;14831 P000.0090;15075 P000.0062;14831 P000.0096;15075 P000.0082;15243 R003.1125;15405 R003.1124"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05797 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-6103) 2097152, degreeTerms% "05797 1;05801 -1;16394 -1;17229 -2;18820 -1;18368 -2;19326 -2;22472 -2;23156 -2;25735 -1;26419 -2;27286 -1;24620 -1;25046 -2;27388 -1;27717 -2;28065 -2;28913 -2;29654 -2;29900 -1;30230 -2;30298 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05801 P000.0049;16394 P001.0367;17229 P001.0368;17229 P001.0369;18820 P001.0370;18368 P001.0371;19326 P001.0372;22472 P001.0373;23156 P001.0374;18368 P001.0375;22472 P001.0376;19326 P001.0377;23156 P001.0378;25735 P001.0430;26419 P001.0380;26419 P001.0431;27286 P001.0382;24620 P001.0383;25046 P001.0384;25046 P001.0385;27388 P001.0386;27717 P001.0387;28065 P001.0388;28913 P001.0389;29654 P001.0390;27717 P001.0432;28913 P001.0392;28065 P001.0433;29654 P001.0394;29900 P001.0395;30230 P001.0396;30230 P001.0397;30298 P001.0398"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05797 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (72471) 8388608, degreeTerms% "05797 1;05800 -1;17004 -1;17229 -1;18700 -1;18820 -1;19183 -1;19326 -1;23055 -2;23156 -2;22311 -1;22472 -1;26367 -1;26419 -1;27235 -1;27286 -1;24971 -1;25046 -1;27361 -1;27388 -1;28016 -1;28065 -1;29563 -2;29654 -2;28835 -1;28913 -1;30139 -1;30230 -1;30262 -1;30298 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05800 P001.0434;17004 P001.0399;17229 P001.0368;18700 P001.0400;18820 P001.0370;19183 P001.0401;19326 P001.0372;23055 P001.0402;23156 P001.0374;22311 P001.0403;22472 P001.0376;23055 P001.0404;23156 P001.0378;26367 P001.0405;26419 P001.0380;27235 P001.0406;27286 P001.0382;24971 P001.0407;25046 P001.0384;27361 P001.0408;27388 P001.0386;28016 P001.0409;28065 P001.0388;29563 P001.0410;29654 P001.0390;28835 P001.0411;28913 P001.0392;29563 P001.0412;29654 P001.0394;30139 P001.0413;30230 P001.0396;30262 P001.0414;30298 P001.0398"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05797 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (72471) 8388608, degreeTerms% "05797 1;05800 -1;17004 -1;17229 -1;18700 -1;18820 -1;22311 -1;22472 -1;23055 -2;23156 -2;19183 -1;19326 -1;26367 -1;26419 -1;27235 -1;27286 -1;24971 -1;25046 -1;27361 -1;27388 -1;28835 -1;28913 -1;29563 -2;29654 -2;28016 -1;28065 -1;30139 -1;30230 -1;30262 -1;30298 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05800 P001.0434;17004 P001.0399;17229 P001.0368;18700 P001.0400;18820 P001.0370;19183 P001.0401;19326 P001.0372;23055 P001.0402;23156 P001.0374;22311 P001.0403;22472 P001.0376;23055 P001.0404;23156 P001.0378;26367 P001.0405;26419 P001.0380;27235 P001.0406;27286 P001.0382;24971 P001.0407;25046 P001.0384;27361 P001.0408;27388 P001.0386;28016 P001.0409;28065 P001.0388;29563 P001.0410;29654 P001.0390;28835 P001.0411;28913 P001.0392;29563 P001.0412;29654 P001.0394;30139 P001.0413;30230 P001.0396;30262 P001.0414;30298 P001.0398"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05797 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (33617) 16777216, degreeTerms% "05797 1;05799 -1;18197 -1;18368 -1;19183 -1;19326 -1;22311 -1;22472 -1;23055 -1;23156 -1;25725 -1;25735 -1;26367 -2;26419 -2;27235 -1;27286 -1;27675 -1;27717 -1;28016 -1;28065 -1;28835 -1;28913 -1;29563 -1;29654 -1;29854 -1;29900 -1;30139 -2;30230 -2;30262 -1;30298 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05799 P001.0434;18197 P001.0423;18368 P001.0371;19183 P001.0401;19326 P001.0372;22311 P001.0416;22472 P001.0373;23055 P001.0402;23156 P001.0374;25725 P001.0424;25735 P001.0430;26367 P001.0405;26419 P001.0380;26367 P001.0418;26419 P001.0431;27235 P001.0406;27286 P001.0382;27675 P001.0425;27717 P001.0387;28016 P001.0409;28065 P001.0388;28835 P001.0420;28913 P001.0389;29563 P001.0410;29654 P001.0390;29854 P001.0426;29900 P001.0395;30139 P001.0413;30230 P001.0396;30139 P001.0422;30230 P001.0397;30262 P001.0414;30298 P001.0398"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05797 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (33617) 16777216, degreeTerms% "05797 1;05799 -1;18197 -1;18368 -1;22311 -1;22472 -1;19183 -1;19326 -1;23055 -1;23156 -1;25725 -1;25735 -1;26367 -2;26419 -2;27235 -1;27286 -1;27675 -1;27717 -1;28835 -1;28913 -1;28016 -1;28065 -1;29563 -1;29654 -1;29854 -1;29900 -1;30139 -2;30230 -2;30262 -1;30298 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05799 P001.0434;18197 P001.0423;18368 P001.0371;19183 P001.0401;19326 P001.0372;22311 P001.0416;22472 P001.0373;23055 P001.0402;23156 P001.0374;25725 P001.0424;25735 P001.0430;26367 P001.0405;26419 P001.0380;26367 P001.0418;26419 P001.0431;27235 P001.0406;27286 P001.0382;27675 P001.0425;27717 P001.0387;28016 P001.0409;28065 P001.0388;28835 P001.0420;28913 P001.0389;29563 P001.0410;29654 P001.0390;29854 P001.0426;29900 P001.0395;30139 P001.0413;30230 P001.0396;30139 P001.0422;30230 P001.0397;30262 P001.0414;30298 P001.0398"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05797 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-35635) 16777216, degreeTerms% "05797 1;05798 -1;24536 -1;24620 -1;24971 -2;25046 -2;27361 -1;27388 -1;27675 -2;27717 -2;28016 -2;28065 -2;28835 -2;28913 -2;29563 -2;29654 -2;29854 -1;29900 -1;30139 -2;30230 -2;30262 -1;30298 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05798 P000.0049;24536 P001.0429;24620 P001.0383;24971 P001.0407;25046 P001.0384;24971 P001.0419;25046 P001.0385;27361 P001.0408;27388 P001.0386;27675 P001.0425;27717 P001.0387;28016 P001.0409;28065 P001.0388;28835 P001.0420;28913 P001.0389;29563 P001.0410;29654 P001.0390;27675 P001.0428;27717 P001.0432;28835 P001.0411;28913 P001.0392;28016 P001.0421;28065 P001.0433;29563 P001.0412;29654 P001.0394;29854 P001.0426;29900 P001.0395;30139 P001.0413;30230 P001.0396;30139 P001.0422;30230 P001.0397;30262 P001.0414;30298 P001.0398"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06224
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06240

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03049 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1153045) 67108864, degreeTerms% "03049 1;03054 -1;05808 -1;08034 -1;08040 -1;10890 -1;10191 -1;11440 -1;13330 -1;14260 -1;10196 -1;13337 -1;11447 -1;14274 -1;14643 -1;15082 -1;15101 -1;15411 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03054 P000.0048;05808 P000.0049;08034 P000.0050;08040 P000.0051;10890 P000.0052;10191 P000.0053;11440 P000.0054;13330 P000.0055;14260 P000.0056;10196 P000.0057;13337 P000.0058;11447 P000.0059;14274 P000.0060;14643 P000.0061;15082 P000.0062;15101 P000.0082;15411 R003.1124"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03049 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-59611) 67108864, degreeTerms% "03049 1;03053 -1;06471 -1;08034 -1;10230 -1;10890 -1;10493 -1;11440 -1;13680 -1;14260 -1;12604 -1;13337 -1;13706 -1;14274 -1;14792 -1;15082 -1;15249 -1;15411 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03053 P000.0048;06471 P000.0065;08034 P000.0050;10230 P000.0093;10890 P000.0052;10493 P000.0067;11440 P000.0054;13680 P000.0088;14260 P000.0056;12604 P000.0089;13337 P000.0058;13706 P000.0094;14274 P000.0060;14792 P000.0090;15082 P000.0062;15249 R003.1125;15411 R003.1124"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03049 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-326255) 33554432, degreeTerms% "03049 1;03052 -1;06506 -1;08040 -1;10230 -1;10890 -1;12707 -1;13330 -1;13680 -1;14260 -1;10521 -1;11447 -1;13706 -1;14274 -1;14849 -1;15101 -1;15249 -1;15411 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03052 P000.0048;06506 P000.0073;08040 P000.0051;10230 P000.0093;10890 P000.0052;12707 P000.0095;13330 P000.0055;13680 P000.0088;14260 P000.0056;10521 P000.0075;11447 P000.0059;13706 P000.0094;14274 P000.0060;14849 P000.0096;15101 P000.0082;15249 R003.1125;15411 R003.1124"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03049 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2766973) 67108864, degreeTerms% "03049 1;03051 -1;08899 -1;10191 -1;10493 -1;11440 -1;12707 -1;13330 -1;13680 -1;14260 -1;13563 -1;14643 -1;14792 -1;15082 -1;14849 -1;15101 -1;15249 -1;15411 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03051 P000.0048;08899 P000.0077;10191 P000.0053;10493 P000.0067;11440 P000.0054;12707 P000.0095;13330 P000.0055;13680 P000.0088;14260 P000.0056;13563 P000.0086;14643 P000.0061;14792 P000.0090;15082 P000.0062;14849 P000.0096;15101 P000.0082;15249 R003.1125;15411 R003.1124"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03049 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-123261) 8388608, degreeTerms% "03049 1;03050 -1;08752 -1;10196 -1;12604 -1;13337 -1;10521 -1;11447 -1;13706 -1;14274 -1;13563 -1;14643 -1;14792 -1;15082 -1;14849 -1;15101 -1;15249 -1;15411 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03050 P000.0048;08752 P000.0079;10196 P000.0057;12604 P000.0089;13337 P000.0058;10521 P000.0075;11447 P000.0059;13706 P000.0094;14274 P000.0060;13563 P000.0086;14643 P000.0061;14792 P000.0090;15082 P000.0062;14849 P000.0096;15101 P000.0082;15249 R003.1125;15411 R003.1124"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05802 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-552095) 67108864, degreeTerms% "05802 1;05808 -1;16395 -1;17230 -1;17231 -1;18822 -1;18369 -1;19328 -1;22473 -1;23158 -1;18370 -1;22474 -1;19329 -1;23160 -1;25736 -1;26420 -1;26423 -1;27287 -1;24621 -1;25048 -1;25049 -1;27390 -1;27718 -1;28066 -1;28914 -1;29655 -1;27721 -1;28915 -1;28069 -1;29656 -1;29901 -1;30231 -1;30232 -1;30299 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05808 P000.0049;16395 P001.0367;17230 P001.0368;17231 P001.0369;18822 P001.0370;18369 P001.0371;19328 P001.0372;22473 P001.0373;23158 P001.0374;18370 P001.0375;22474 P001.0376;19329 P001.0377;23160 P001.0378;25736 P001.0379;26420 P001.0380;26423 P001.0431;27287 P001.0382;24621 P001.0383;25048 P001.0384;25049 P001.0385;27390 P001.0386;27718 P001.0387;28066 P001.0388;28914 P001.0389;29655 P001.0390;27721 P001.0432;28915 P001.0392;28069 P001.0433;29656 P001.0394;29901 P001.0395;30231 P001.0396;30232 P001.0397;30299 P001.0398"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05802 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (675405) 67108864, degreeTerms% "05802 1;05807 -1;17005 -1;17230 -1;18702 -1;18822 -1;19185 -1;19328 -1;23057 -1;23158 -1;22313 -1;22474 -1;23059 -1;23160 -1;26368 -1;26420 -1;27236 -1;27287 -1;24973 -1;25048 -1;27363 -1;27390 -1;28017 -1;28066 -1;29564 -1;29655 -1;28837 -1;28915 -1;29565 -1;29656 -1;30140 -1;30231 -1;30263 -1;30299 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05807 P000.0049;17005 P001.0399;17230 P001.0368;18702 P001.0400;18822 P001.0370;19185 P001.0401;19328 P001.0372;23057 P001.0402;23158 P001.0374;22313 P001.0403;22474 P001.0376;23059 P001.0404;23160 P001.0378;26368 P001.0405;26420 P001.0380;27236 P001.0406;27287 P001.0382;24973 P001.0407;25048 P001.0384;27363 P001.0408;27390 P001.0386;28017 P001.0409;28066 P001.0388;29564 P001.0410;29655 P001.0390;28837 P001.0411;28915 P001.0392;29565 P001.0412;29656 P001.0394;30140 P001.0413;30231 P001.0396;30263 P001.0414;30299 P001.0398"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05802 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-616847) 67108864, degreeTerms% "05802 1;05806 -1;17007 -1;17231 -1;18702 -1;18822 -1;22312 -1;22473 -1;23057 -1;23158 -1;19186 -1;19329 -1;23059 -1;23160 -1;26371 -1;26423 -1;27236 -1;27287 -1;24974 -1;25049 -1;27363 -1;27390 -1;28836 -1;28914 -1;29564 -1;29655 -1;28020 -1;28069 -1;29565 -1;29656 -1;30141 -1;30232 -1;30263 -1;30299 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05806 P000.0049;17007 P001.0415;17231 P001.0369;18702 P001.0400;18822 P001.0370;22312 P001.0416;22473 P001.0373;23057 P001.0402;23158 P001.0374;19186 P001.0417;19329 P001.0377;23059 P001.0404;23160 P001.0378;26371 P001.0418;26423 P001.0431;27236 P001.0406;27287 P001.0382;24974 P001.0419;25049 P001.0385;27363 P001.0408;27390 P001.0386;28836 P001.0420;28914 P001.0389;29564 P001.0410;29655 P001.0390;28020 P001.0421;28069 P001.0433;29565 P001.0412;29656 P001.0394;30141 P001.0422;30232 P001.0397;30263 P001.0414;30299 P001.0398"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05802 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-106421) 67108864, degreeTerms% "05802 1;05805 -1;18198 -1;18369 -1;19185 -1;19328 -1;22312 -1;22473 -1;23057 -1;23158 -1;25721 -1;25736 -1;26368 -1;26420 -1;26371 -1;26423 -1;27236 -1;27287 -1;27676 -1;27718 -1;28017 -1;28066 -1;28836 -1;28914 -1;29564 -1;29655 -1;29855 -1;29901 -1;30140 -1;30231 -1;30141 -1;30232 -1;30263 -1;30299 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05805 P000.0049;18198 P001.0423;18369 P001.0371;19185 P001.0401;19328 P001.0372;22312 P001.0416;22473 P001.0373;23057 P001.0402;23158 P001.0374;25721 P001.0440;25736 P001.0379;26368 P001.0405;26420 P001.0380;26371 P001.0418;26423 P001.0431;27236 P001.0406;27287 P001.0382;27676 P001.0425;27718 P001.0387;28017 P001.0409;28066 P001.0388;28836 P001.0420;28914 P001.0389;29564 P001.0410;29655 P001.0390;29855 P001.0426;29901 P001.0395;30140 P001.0413;30231 P001.0396;30141 P001.0422;30232 P001.0397;30263 P001.0414;30299 P001.0398"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05802 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (201885) 33554432, degreeTerms% "05802 1;05804 -1;18192 -1;18370 -1;22313 -1;22474 -1;19186 -1;19329 -1;23059 -1;23160 -1;25721 -1;25736 -1;26368 -1;26420 -1;26371 -1;26423 -1;27236 -1;27287 -1;27679 -1;27721 -1;28837 -1;28915 -1;28020 -1;28069 -1;29565 -1;29656 -1;29855 -1;29901 -1;30140 -1;30231 -1;30141 -1;30232 -1;30263 -1;30299 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05804 P000.0049;18192 P001.0427;18370 P001.0375;22313 P001.0403;22474 P001.0376;19186 P001.0417;19329 P001.0377;23059 P001.0404;23160 P001.0378;25721 P001.0440;25736 P001.0379;26368 P001.0405;26420 P001.0380;26371 P001.0418;26423 P001.0431;27236 P001.0406;27287 P001.0382;27679 P001.0428;27721 P001.0432;28837 P001.0411;28915 P001.0392;28020 P001.0421;28069 P001.0433;29565 P001.0412;29656 P001.0394;29855 P001.0426;29901 P001.0395;30140 P001.0413;30231 P001.0396;30141 P001.0422;30232 P001.0397;30263 P001.0414;30299 P001.0398"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05802 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-246107) 16777216, degreeTerms% "05802 1;05803 -1;24537 -1;24621 -1;24973 -1;25048 -1;24974 -1;25049 -1;27363 -1;27390 -1;27676 -1;27718 -1;28017 -1;28066 -1;28836 -1;28914 -1;29564 -1;29655 -1;27679 -1;27721 -1;28837 -1;28915 -1;28020 -1;28069 -1;29565 -1;29656 -1;29855 -1;29901 -1;30140 -1;30231 -1;30141 -1;30232 -1;30263 -1;30299 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05803 P000.0049;24537 P001.0429;24621 P001.0383;24973 P001.0407;25048 P001.0384;24974 P001.0419;25049 P001.0385;27363 P001.0408;27390 P001.0386;27676 P001.0425;27718 P001.0387;28017 P001.0409;28066 P001.0388;28836 P001.0420;28914 P001.0389;29564 P001.0410;29655 P001.0390;27679 P001.0428;27721 P001.0432;28837 P001.0411;28915 P001.0392;28020 P001.0421;28069 P001.0433;29565 P001.0412;29656 P001.0394;29855 P001.0426;29901 P001.0395;30140 P001.0413;30231 P001.0396;30141 P001.0422;30232 P001.0397;30263 P001.0414;30299 P001.0398"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03070 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-391089) 67108864, degreeTerms% "03070 1;03075 -1;05815 -1;08047 -1;08066 -1;10923 -1;10210 -1;11460 -1;13349 -1;14287 -1;10184 -1;13369 -1;11474 -1;14320 -1;14638 -1;15108 -1;15125 -1;15417 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03075 P000.0048;05815 P000.0049;08047 P000.0050;08066 P000.0051;10923 P000.0052;10210 P000.0053;11460 P000.0054;13349 P000.0055;14287 P000.0056;10184 P000.0083;13369 P000.0058;11474 P000.0059;14320 P000.0060;14638 P000.0085;15108 P000.0062;15125 P000.0082;15417 R003.1124"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03070 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-194211) 33554432, degreeTerms% "03070 1;03074 -1;06513 -1;08047 -1;10251 -1;10923 -1;10584 -1;11460 -1;13774 -1;14287 -1;12590 -1;13369 -1;13807 -1;14320 -1;14785 -1;15108 -1;15255 -1;15417 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03074 P000.0048;06513 P000.0065;08047 P000.0050;10251 P000.0093;10923 P000.0052;10584 P000.0067;11460 P000.0054;13774 P000.0088;14287 P000.0056;12590 P000.0089;13369 P000.0058;13807 P000.0094;14320 P000.0060;14785 P000.0090;15108 P000.0062;15255 R003.1125;15417 R003.1124"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03070 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-519547) 67108864, degreeTerms% "03070 1;03073 -1;06653 -1;08066 -1;10251 -1;10923 -1;12741 -1;13349 -1;13774 -1;14287 -1;10710 -1;11474 -1;13807 -1;14320 -1;14874 -1;15125 -1;15255 -1;15417 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03073 P000.0048;06653 P000.0073;08066 P000.0051;10251 P000.0093;10923 P000.0052;12741 P000.0074;13349 P000.0055;13774 P000.0088;14287 P000.0056;10710 P000.0075;11474 P000.0059;13807 P000.0094;14320 P000.0060;14874 P000.0096;15125 P000.0082;15255 R003.1125;15417 R003.1124"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03070 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-144841) 33554432, degreeTerms% "03070 1;03072 -1;08906 -1;10210 -1;10584 -1;11460 -1;12741 -1;13349 -1;13774 -1;14287 -1;13523 -1;14638 -1;14785 -1;15108 -1;14874 -1;15125 -1;15255 -1;15417 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03072 P000.0048;08906 P000.0077;10210 P000.0053;10584 P000.0067;11460 P000.0054;12741 P000.0074;13349 P000.0055;13774 P000.0088;14287 P000.0056;13523 P000.0086;14638 P000.0085;14785 P000.0090;15108 P000.0062;14874 P000.0096;15125 P000.0082;15255 R003.1125;15417 R003.1124"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03070 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-197929) 67108864, degreeTerms% "03070 1;03071 -1;08717 -1;10184 -1;12590 -1;13369 -1;10710 -1;11474 -1;13807 -1;14320 -1;13523 -1;14638 -1;14785 -1;15108 -1;14874 -1;15125 -1;15255 -1;15417 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03071 P000.0048;08717 P000.0079;10184 P000.0083;12590 P000.0089;13369 P000.0058;10710 P000.0075;11474 P000.0059;13807 P000.0094;14320 P000.0060;13523 P000.0086;14638 P000.0085;14785 P000.0090;15108 P000.0062;14874 P000.0096;15125 P000.0082;15255 R003.1125;15417 R003.1124"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06240
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06256

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05809 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-637513) 67108864, degreeTerms% "05809 1;05815 -1;16396 -1;17232 -1;17235 -1;18827 -1;18372 -1;19331 -1;22476 -1;23162 -1;18368 -1;22479 -1;19333 -1;23167 -1;25735 -1;26424 -1;26427 -1;27288 -1;24623 -1;25051 -1;25053 -1;27392 -1;27722 -1;28070 -1;28916 -1;29657 -1;27725 -1;28918 -1;28073 -1;29659 -1;29902 -1;30233 -1;30235 -1;30300 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05815 P000.0049;16396 P001.0367;17232 P001.0368;17235 P001.0369;18827 P001.0370;18372 P001.0371;19331 P001.0372;22476 P001.0373;23162 P001.0374;18368 P001.0435;22479 P001.0376;19333 P001.0377;23167 P001.0378;25735 P001.0439;26424 P001.0380;26427 P001.0431;27288 P001.0382;24623 P001.0383;25051 P001.0384;25053 P001.0385;27392 P001.0386;27722 P001.0387;28070 P001.0388;28916 P001.0389;29657 P001.0390;27725 P001.0432;28918 P001.0392;28073 P001.0433;29659 P001.0394;29902 P001.0395;30233 P001.0396;30235 P001.0397;30300 P001.0398"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05809 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (174063) 16777216, degreeTerms% "05809 1;05814 -1;17008 -1;17232 -1;18707 -1;18827 -1;19192 -1;19331 -1;23066 -1;23162 -1;22320 -1;22479 -1;23073 -1;23167 -1;26372 -1;26424 -1;27237 -1;27288 -1;24980 -1;25051 -1;27370 -1;27392 -1;28021 -1;28070 -1;29566 -1;29657 -1;28840 -1;28918 -1;29568 -1;29659 -1;30142 -1;30233 -1;30264 -1;30300 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05814 P000.0049;17008 P001.0399;17232 P001.0368;18707 P001.0400;18827 P001.0370;19192 P001.0401;19331 P001.0372;23066 P001.0402;23162 P001.0374;22320 P001.0403;22479 P001.0376;23073 P001.0404;23167 P001.0378;26372 P001.0405;26424 P001.0380;27237 P001.0406;27288 P001.0382;24980 P001.0407;25051 P001.0384;27370 P001.0408;27392 P001.0386;28021 P001.0409;28070 P001.0388;29566 P001.0410;29657 P001.0390;28840 P001.0411;28918 P001.0392;29568 P001.0412;29659 P001.0394;30142 P001.0413;30233 P001.0396;30264 P001.0414;30300 P001.0398"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05809 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (424255) 67108864, degreeTerms% "05809 1;05813 -1;17013 -1;17235 -1;18707 -1;18827 -1;22316 -1;22476 -1;23066 -1;23162 -1;19195 -1;19333 -1;23073 -1;23167 -1;26381 -1;26427 -1;27237 -1;27288 -1;24983 -1;25053 -1;27370 -1;27392 -1;28838 -1;28916 -1;29566 -1;29657 -1;28030 -1;28073 -1;29568 -1;29659 -1;30144 -1;30235 -1;30264 -1;30300 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05813 P000.0049;17013 P001.0415;17235 P001.0369;18707 P001.0400;18827 P001.0370;22316 P001.0416;22476 P001.0373;23066 P001.0402;23162 P001.0374;19195 P001.0417;19333 P001.0377;23073 P001.0404;23167 P001.0378;26381 P001.0418;26427 P001.0431;27237 P001.0406;27288 P001.0382;24983 P001.0419;25053 P001.0385;27370 P001.0408;27392 P001.0386;28838 P001.0420;28916 P001.0389;29566 P001.0410;29657 P001.0390;28030 P001.0421;28073 P001.0433;29568 P001.0412;29659 P001.0394;30144 P001.0422;30235 P001.0397;30264 P001.0414;30300 P001.0398"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05809 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2019497) 67108864, degreeTerms% "05809 1;05812 -1;18199 -1;18372 -1;19192 -1;19331 -1;22316 -1;22476 -1;23066 -1;23162 -1;25717 -1;25735 -1;26372 -1;26424 -1;26381 -1;26427 -1;27237 -1;27288 -1;27680 -1;27722 -1;28021 -1;28070 -1;28838 -1;28916 -1;29566 -1;29657 -1;29856 -1;29902 -1;30142 -1;30233 -1;30144 -1;30235 -1;30264 -1;30300 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05812 P000.0049;18199 P001.0423;18372 P001.0371;19192 P001.0401;19331 P001.0372;22316 P001.0416;22476 P001.0373;23066 P001.0402;23162 P001.0374;25717 P001.0440;25735 P001.0439;26372 P001.0405;26424 P001.0380;26381 P001.0418;26427 P001.0431;27237 P001.0406;27288 P001.0382;27680 P001.0425;27722 P001.0387;28021 P001.0409;28070 P001.0388;28838 P001.0420;28916 P001.0389;29566 P001.0410;29657 P001.0390;29856 P001.0426;29902 P001.0395;30142 P001.0413;30233 P001.0396;30144 P001.0422;30235 P001.0397;30264 P001.0414;30300 P001.0398"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05809 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1202375) 67108864, degreeTerms% "05809 1;05811 -1;18190 -1;18368 -1;22320 -1;22479 -1;19195 -1;19333 -1;23073 -1;23167 -1;25717 -1;25735 -1;26372 -1;26424 -1;26381 -1;26427 -1;27237 -1;27288 -1;27689 -1;27725 -1;28840 -1;28918 -1;28030 -1;28073 -1;29568 -1;29659 -1;29856 -1;29902 -1;30142 -1;30233 -1;30144 -1;30235 -1;30264 -1;30300 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05811 P000.0049;18190 P001.0427;18368 P001.0435;22320 P001.0403;22479 P001.0376;19195 P001.0417;19333 P001.0377;23073 P001.0404;23167 P001.0378;25717 P001.0440;25735 P001.0439;26372 P001.0405;26424 P001.0380;26381 P001.0418;26427 P001.0431;27237 P001.0406;27288 P001.0382;27689 P001.0428;27725 P001.0432;28840 P001.0411;28918 P001.0392;28030 P001.0421;28073 P001.0433;29568 P001.0412;29659 P001.0394;29856 P001.0426;29902 P001.0395;30142 P001.0413;30233 P001.0396;30144 P001.0422;30235 P001.0397;30264 P001.0414;30300 P001.0398"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05809 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-103477) 67108864, degreeTerms% "05809 1;05810 -1;24539 -1;24623 -1;24980 -1;25051 -1;24983 -1;25053 -1;27370 -1;27392 -1;27680 -1;27722 -1;28021 -1;28070 -1;28838 -1;28916 -1;29566 -1;29657 -1;27689 -1;27725 -1;28840 -1;28918 -1;28030 -1;28073 -1;29568 -1;29659 -1;29856 -1;29902 -1;30142 -1;30233 -1;30144 -1;30235 -1;30264 -1;30300 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05810 P000.0049;24539 P001.0429;24623 P001.0383;24980 P001.0407;25051 P001.0384;24983 P001.0419;25053 P001.0385;27370 P001.0408;27392 P001.0386;27680 P001.0425;27722 P001.0387;28021 P001.0409;28070 P001.0388;28838 P001.0420;28916 P001.0389;29566 P001.0410;29657 P001.0390;27689 P001.0428;27725 P001.0432;28840 P001.0411;28918 P001.0392;28030 P001.0421;28073 P001.0433;29568 P001.0412;29659 P001.0394;29856 P001.0426;29902 P001.0395;30142 P001.0413;30233 P001.0396;30144 P001.0422;30235 P001.0397;30264 P001.0414;30300 P001.0398"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03085 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1555015) 33554432, degreeTerms% "03085 1;03088 -1;05820 -1;08060 -2;10928 -1;10203 -2;11467 -2;13356 -2;14300 -2;14648 -1;15120 -2;15421 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03088 P000.0080;05820 P000.0049;08060 P000.0050;08060 P000.0051;10928 P000.0052;10203 P000.0091;11467 P000.0054;13356 P000.0055;14300 P000.0056;10203 P000.0083;13356 P000.0058;11467 P000.0059;14300 P000.0060;14648 P000.0092;15120 P000.0062;15120 P000.0082;15421 R003.1124"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03085 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1396369) 67108864, degreeTerms% "03085 1;03087 -1;06548 -1;08060 -1;10262 -1;10928 -1;10612 -1;11467 -1;13786 -2;14300 -2;12643 -1;13356 -1;14817 -1;15120 -1;15259 -1;15421 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03087 P000.0080;06548 P000.0065;08060 P000.0050;10262 P000.0097;10928 P000.0052;10612 P000.0067;11467 P000.0054;13786 P000.0088;14300 P000.0056;12643 P000.0089;13356 P000.0058;13786 P000.0094;14300 P000.0060;14817 P000.0090;15120 P000.0062;15259 R003.1125;15421 R003.1124"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03085 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1396369) 67108864, degreeTerms% "03085 1;03087 -1;06548 -1;08060 -1;10262 -1;10928 -1;12643 -1;13356 -1;13786 -2;14300 -2;10612 -1;11467 -1;14817 -1;15120 -1;15259 -1;15421 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03087 P000.0080;06548 P000.0065;08060 P000.0050;10262 P000.0097;10928 P000.0052;10612 P000.0067;11467 P000.0054;13786 P000.0088;14300 P000.0056;12643 P000.0089;13356 P000.0058;13786 P000.0094;14300 P000.0060;14817 P000.0090;15120 P000.0062;15259 R003.1125;15421 R003.1124"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03085 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-470527) 33554432, degreeTerms% "03085 1;03086 -1;08759 -1;10203 -1;10612 -1;11467 -1;12643 -1;13356 -1;13786 -1;14300 -1;13536 -1;14648 -1;14817 -2;15120 -2;15259 -1;15421 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03086 P000.0080;08759 P000.0077;10203 P000.0091;10612 P000.0067;11467 P000.0054;12643 P000.0095;13356 P000.0055;13786 P000.0088;14300 P000.0056;13536 P000.0078;14648 P000.0092;14817 P000.0090;15120 P000.0062;14817 P000.0096;15120 P000.0082;15259 R003.1125;15421 R003.1124"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03085 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-470527) 33554432, degreeTerms% "03085 1;03086 -1;08759 -1;10203 -1;12643 -1;13356 -1;10612 -1;11467 -1;13786 -1;14300 -1;13536 -1;14648 -1;14817 -2;15120 -2;15259 -1;15421 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03086 P000.0080;08759 P000.0077;10203 P000.0091;10612 P000.0067;11467 P000.0054;12643 P000.0095;13356 P000.0055;13786 P000.0088;14300 P000.0056;13536 P000.0078;14648 P000.0092;14817 P000.0090;15120 P000.0062;14817 P000.0096;15120 P000.0082;15259 R003.1125;15421 R003.1124"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05816 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (60245) 33554432, degreeTerms% "05816 1;05820 -1;16397 -1;17234 -2;18828 -1;18371 -2;19332 -2;22477 -2;23164 -2;25737 -1;26426 -2;27289 -1;24624 -1;25052 -2;27393 -1;27724 -2;28072 -2;28917 -2;29658 -2;29903 -1;30234 -2;30301 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05820 P000.0049;16397 P001.0367;17234 P001.0368;17234 P001.0369;18828 P001.0370;18371 R003.1120;19332 P001.0372;22477 P001.0373;23164 P001.0374;18371 P001.0435;22477 P001.0376;19332 P001.0377;23164 P001.0378;25737 R003.1121;26426 P001.0380;26426 P001.0431;27289 P001.0382;24624 P001.0383;25052 P001.0384;25052 P001.0385;27393 P001.0386;27724 P001.0387;28072 P001.0388;28917 P001.0389;29658 P001.0390;27724 P001.0432;28917 P001.0392;28072 P001.0433;29658 P001.0394;29903 P001.0395;30234 P001.0396;30234 P001.0397;30301 P001.0398"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05816 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (606145) 67108864, degreeTerms% "05816 1;05819 -1;17010 -1;17234 -1;18708 -1;18828 -1;19193 -1;19332 -1;23068 -2;23164 -2;22317 -1;22477 -1;26375 -1;26426 -1;27238 -1;27289 -1;24981 -1;25052 -1;27371 -1;27393 -1;28024 -1;28072 -1;29567 -2;29658 -2;28839 -1;28917 -1;30143 -1;30234 -1;30265 -1;30301 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05819 P001.0434;17010 P001.0399;17234 P001.0368;18708 P001.0400;18828 P001.0370;19193 P001.0401;19332 P001.0372;23068 P001.0402;23164 P001.0374;22317 P001.0403;22477 P001.0376;23068 P001.0404;23164 P001.0378;26375 P001.0405;26426 P001.0380;27238 P001.0406;27289 P001.0382;24981 P001.0407;25052 P001.0384;27371 P001.0408;27393 P001.0386;28024 P001.0409;28072 P001.0388;29567 P001.0410;29658 P001.0390;28839 P001.0411;28917 P001.0392;29567 P001.0412;29658 P001.0394;30143 P001.0413;30234 P001.0396;30265 P001.0414;30301 P001.0398"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05816 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (606145) 67108864, degreeTerms% "05816 1;05819 -1;17010 -1;17234 -1;18708 -1;18828 -1;22317 -1;22477 -1;23068 -2;23164 -2;19193 -1;19332 -1;26375 -1;26426 -1;27238 -1;27289 -1;24981 -1;25052 -1;27371 -1;27393 -1;28839 -1;28917 -1;29567 -2;29658 -2;28024 -1;28072 -1;30143 -1;30234 -1;30265 -1;30301 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05819 P001.0434;17010 P001.0399;17234 P001.0368;18708 P001.0400;18828 P001.0370;19193 P001.0401;19332 P001.0372;23068 P001.0402;23164 P001.0374;22317 P001.0403;22477 P001.0376;23068 P001.0404;23164 P001.0378;26375 P001.0405;26426 P001.0380;27238 P001.0406;27289 P001.0382;24981 P001.0407;25052 P001.0384;27371 P001.0408;27393 P001.0386;28024 P001.0409;28072 P001.0388;29567 P001.0410;29658 P001.0390;28839 P001.0411;28917 P001.0392;29567 P001.0412;29658 P001.0394;30143 P001.0413;30234 P001.0396;30265 P001.0414;30301 P001.0398"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05816 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (16943) 4194304, degreeTerms% "05816 1;05818 -1;18193 -1;18371 -1;19193 -1;19332 -1;22317 -1;22477 -1;23068 -1;23164 -1;25719 -1;25737 -1;26375 -2;26426 -2;27238 -1;27289 -1;27683 -1;27724 -1;28024 -1;28072 -1;28839 -1;28917 -1;29567 -1;29658 -1;29857 -1;29903 -1;30143 -2;30234 -2;30265 -1;30301 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05818 P001.0434;18193 P001.0423;18371 R003.1120;19193 P001.0401;19332 P001.0372;22317 P001.0416;22477 P001.0373;23068 P001.0402;23164 P001.0374;25719 P001.0424;25737 R003.1121;26375 P001.0405;26426 P001.0380;26375 P001.0418;26426 P001.0431;27238 P001.0406;27289 P001.0382;27683 P001.0425;27724 P001.0387;28024 P001.0409;28072 P001.0388;28839 P001.0420;28917 P001.0389;29567 P001.0410;29658 P001.0390;29857 P001.0426;29903 P001.0395;30143 P001.0413;30234 P001.0396;30143 P001.0422;30234 P001.0397;30265 P001.0414;30301 P001.0398"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05816 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (16943) 4194304, degreeTerms% "05816 1;05818 -1;18193 -1;18371 -1;22317 -1;22477 -1;19193 -1;19332 -1;23068 -1;23164 -1;25719 -1;25737 -1;26375 -2;26426 -2;27238 -1;27289 -1;27683 -1;27724 -1;28839 -1;28917 -1;28024 -1;28072 -1;29567 -1;29658 -1;29857 -1;29903 -1;30143 -2;30234 -2;30265 -1;30301 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05818 P001.0434;18193 P001.0423;18371 R003.1120;19193 P001.0401;19332 P001.0372;22317 P001.0416;22477 P001.0373;23068 P001.0402;23164 P001.0374;25719 P001.0424;25737 R003.1121;26375 P001.0405;26426 P001.0380;26375 P001.0418;26426 P001.0431;27238 P001.0406;27289 P001.0382;27683 P001.0425;27724 P001.0387;28024 P001.0409;28072 P001.0388;28839 P001.0420;28917 P001.0389;29567 P001.0410;29658 P001.0390;29857 P001.0426;29903 P001.0395;30143 P001.0413;30234 P001.0396;30143 P001.0422;30234 P001.0397;30265 P001.0414;30301 P001.0398"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06256
end
