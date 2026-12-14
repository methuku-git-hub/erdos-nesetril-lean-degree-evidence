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
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P012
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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06144

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05733 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1137661) 67108864, degreeTerms% "05733 1;05739 -1;16383 -1;17204 -1;17210 -1;18801 -1;18351 -1;19300 -1;22442 -1;23126 -1;18357 -1;22449 -1;19314 -1;23134 -1;25732 -1;26393 -1;26402 -1;27258 -1;24606 -1;25023 -1;25031 -1;27381 -1;27700 -1;28042 -1;28863 -1;29593 -1;27708 -1;28872 -1;28051 -1;29603 -1;29876 -1;30169 -1;30179 -1;30284 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05739 P000.0049;16383 P001.0367;17204 P001.0368;17210 P001.0369;18801 P001.0370;18351 P001.0371;19300 P001.0372;22442 P001.0373;23126 P001.0374;18357 P001.0375;22449 P001.0376;19314 P001.0377;23134 P001.0378;25732 P001.0379;26393 P001.0380;26402 P001.0381;27258 P001.0382;24606 P001.0383;25023 P001.0384;25031 P001.0385;27381 P001.0386;27700 P001.0387;28042 P001.0388;28863 P001.0389;29593 P001.0390;27708 P001.0391;28872 P001.0392;28051 P001.0393;29603 P001.0394;29876 P001.0395;30169 P001.0396;30179 P001.0397;30284 P001.0398"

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
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05733 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-5843) 16777216, degreeTerms% "05733 1;05738 -1;16977 -1;17204 -1;18687 -1;18801 -1;19151 -1;19300 -1;23019 -1;23126 -1;22286 -1;22449 -1;23027 -1;23134 -1;26326 -1;26393 -1;27207 -1;27258 -1;24939 -1;25023 -1;27345 -1;27381 -1;27975 -1;28042 -1;29502 -1;29593 -1;28794 -1;28872 -1;29512 -1;29603 -1;30078 -1;30169 -1;30248 -1;30284 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05738 P000.0049;16977 P001.0399;17204 P001.0368;18687 P001.0400;18801 P001.0370;19151 P001.0401;19300 P001.0372;23019 P001.0402;23126 P001.0374;22286 P001.0403;22449 P001.0376;23027 P001.0404;23134 P001.0378;26326 P001.0405;26393 P001.0380;27207 P001.0406;27258 P001.0382;24939 P001.0407;25023 P001.0384;27345 P001.0408;27381 P001.0386;27975 P001.0409;28042 P001.0388;29502 P001.0410;29593 P001.0390;28794 P001.0411;28872 P001.0392;29512 P001.0412;29603 P001.0394;30078 P001.0413;30169 P001.0396;30248 P001.0414;30284 P001.0398"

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
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05733 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (405225) 67108864, degreeTerms% "05733 1;05737 -1;16983 -1;17210 -1;18687 -1;18801 -1;22278 -1;22442 -1;23019 -1;23126 -1;19167 -1;19314 -1;23027 -1;23134 -1;26342 -1;26402 -1;27207 -1;27258 -1;24947 -1;25031 -1;27345 -1;27381 -1;28785 -1;28863 -1;29502 -1;29593 -1;27991 -1;28051 -1;29512 -1;29603 -1;30088 -1;30179 -1;30248 -1;30284 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05737 P000.0049;16983 P001.0415;17210 P001.0369;18687 P001.0400;18801 P001.0370;22278 P001.0416;22442 P001.0373;23019 P001.0402;23126 P001.0374;19167 P001.0417;19314 P001.0377;23027 P001.0404;23134 P001.0378;26342 P001.0418;26402 P001.0381;27207 P001.0406;27258 P001.0382;24947 P001.0419;25031 P001.0385;27345 P001.0408;27381 P001.0386;28785 P001.0420;28863 P001.0389;29502 P001.0410;29593 P001.0390;27991 P001.0421;28051 P001.0393;29512 P001.0412;29603 P001.0394;30088 P001.0422;30179 P001.0397;30248 P001.0414;30284 P001.0398"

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
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05733 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (52957) 16777216, degreeTerms% "05733 1;05736 -1;18168 -1;18351 -1;19151 -1;19300 -1;22278 -1;22442 -1;23019 -1;23126 -1;25708 -1;25732 -1;26326 -1;26393 -1;26342 -1;26402 -1;27207 -1;27258 -1;27644 -1;27700 -1;27975 -1;28042 -1;28785 -1;28863 -1;29502 -1;29593 -1;29830 -1;29876 -1;30078 -1;30169 -1;30088 -1;30179 -1;30248 -1;30284 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05736 P000.0049;18168 P001.0423;18351 P001.0371;19151 P001.0401;19300 P001.0372;22278 P001.0416;22442 P001.0373;23019 P001.0402;23126 P001.0374;25708 P001.0424;25732 P001.0379;26326 P001.0405;26393 P001.0380;26342 P001.0418;26402 P001.0381;27207 P001.0406;27258 P001.0382;27644 P001.0425;27700 P001.0387;27975 P001.0409;28042 P001.0388;28785 P001.0420;28863 P001.0389;29502 P001.0410;29593 P001.0390;29830 P001.0426;29876 P001.0395;30078 P001.0413;30169 P001.0396;30088 P001.0422;30179 P001.0397;30248 P001.0414;30284 P001.0398"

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
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05733 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (46531) 16777216, degreeTerms% "05733 1;05735 -1;18178 -1;18357 -1;22286 -1;22449 -1;19167 -1;19314 -1;23027 -1;23134 -1;25708 -1;25732 -1;26326 -1;26393 -1;26342 -1;26402 -1;27207 -1;27258 -1;27658 -1;27708 -1;28794 -1;28872 -1;27991 -1;28051 -1;29512 -1;29603 -1;29830 -1;29876 -1;30078 -1;30169 -1;30088 -1;30179 -1;30248 -1;30284 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05735 P000.0049;18178 P001.0427;18357 P001.0375;22286 P001.0403;22449 P001.0376;19167 P001.0417;19314 P001.0377;23027 P001.0404;23134 P001.0378;25708 P001.0424;25732 P001.0379;26326 P001.0405;26393 P001.0380;26342 P001.0418;26402 P001.0381;27207 P001.0406;27258 P001.0382;27658 P001.0428;27708 P001.0391;28794 P001.0411;28872 P001.0392;27991 P001.0421;28051 P001.0393;29512 P001.0412;29603 P001.0394;29830 P001.0426;29876 P001.0395;30078 P001.0413;30169 P001.0396;30088 P001.0422;30179 P001.0397;30248 P001.0414;30284 P001.0398"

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
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05733 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-532859) 67108864, degreeTerms% "05733 1;05734 -1;24523 -1;24606 -1;24939 -1;25023 -1;24947 -1;25031 -1;27345 -1;27381 -1;27644 -1;27700 -1;27975 -1;28042 -1;28785 -1;28863 -1;29502 -1;29593 -1;27658 -1;27708 -1;28794 -1;28872 -1;27991 -1;28051 -1;29512 -1;29603 -1;29830 -1;29876 -1;30078 -1;30169 -1;30088 -1;30179 -1;30248 -1;30284 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05734 P000.0049;24523 P001.0429;24606 P001.0383;24939 P001.0407;25023 P001.0384;24947 P001.0419;25031 P001.0385;27345 P001.0408;27381 P001.0386;27644 P001.0425;27700 P001.0387;27975 P001.0409;28042 P001.0388;28785 P001.0420;28863 P001.0389;29502 P001.0410;29593 P001.0390;27658 P001.0428;27708 P001.0391;28794 P001.0411;28872 P001.0392;27991 P001.0421;28051 P001.0393;29512 P001.0412;29603 P001.0394;29830 P001.0426;29876 P001.0395;30078 P001.0413;30169 P001.0396;30088 P001.0422;30179 P001.0397;30248 P001.0414;30284 P001.0398"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02939 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1033407) 67108864, degreeTerms% "02939 1;02944 -1;05746 -1;07954 -1;07987 -1;10831 -1;10057 -1;11306 -1;13239 -1;14176 -1;10144 -1;13293 -1;11400 -1;14214 -1;14604 -1;14961 -1;15020 -1;15365 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02944 P000.0048;05746 P000.0049;07954 P000.0050;07987 P000.0051;10831 P000.0052;10057 P000.0091;11306 P000.0054;13239 P000.0055;14176 P000.0056;10144 P000.0083;13293 P000.0058;11400 P000.0059;14214 P000.0060;14604 P000.0092;14961 P000.0062;15020 P000.0082;15365 P000.0064"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02939 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1620019) 67108864, degreeTerms% "02939 1;02943 -1;06618 -1;07954 -1;10253 -1;10831 -1;10626 -1;11306 -1;13728 -1;14176 -1;12716 -1;13293 -1;13775 -1;14214 -1;14726 -1;14961 -1;15203 -1;15365 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02943 P000.0048;06618 P000.0065;07954 P000.0050;10253 P000.0066;10831 P000.0052;10626 P000.0067;11306 P000.0054;13728 P000.0068;14176 P000.0056;12716 P000.0069;13293 P000.0058;13775 P000.0070;14214 P000.0060;14726 P000.0071;14961 P000.0062;15203 P000.0072;15365 P000.0064"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02939 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-709687) 67108864, degreeTerms% "02939 1;02942 -1;06639 -1;07987 -1;10253 -1;10831 -1;12677 -1;13239 -1;13728 -1;14176 -1;10689 -1;11400 -1;13775 -1;14214 -1;14832 -1;15020 -1;15203 -1;15365 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02942 P000.0048;06639 P000.0073;07987 P000.0051;10253 P000.0066;10831 P000.0052;12677 P000.0074;13239 P000.0055;13728 P000.0068;14176 P000.0056;10689 P000.0075;11400 P000.0059;13775 P000.0070;14214 P000.0060;14832 P000.0076;15020 P000.0082;15203 P000.0072;15365 P000.0064"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02939 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1330113) 67108864, degreeTerms% "02939 1;02941 -1;08661 -1;10057 -1;10626 -1;11306 -1;12677 -1;13239 -1;13728 -1;14176 -1;13462 -1;14604 -1;14726 -1;14961 -1;14832 -1;15020 -1;15203 -1;15365 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02941 P000.0048;08661 P000.0077;10057 P000.0091;10626 P000.0067;11306 P000.0054;12677 P000.0074;13239 P000.0055;13728 P000.0068;14176 P000.0056;13462 P000.0078;14604 P000.0092;14726 P000.0071;14961 P000.0062;14832 P000.0076;15020 P000.0082;15203 P000.0072;15365 P000.0064"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02939 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-422243) 33554432, degreeTerms% "02939 1;02940 -1;08871 -1;10144 -1;12716 -1;13293 -1;10689 -1;11400 -1;13775 -1;14214 -1;13462 -1;14604 -1;14726 -1;14961 -1;14832 -1;15020 -1;15203 -1;15365 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02940 P000.0048;08871 P000.0079;10144 P000.0083;12716 P000.0069;13293 P000.0058;10689 P000.0075;11400 P000.0059;13775 P000.0070;14214 P000.0060;13462 P000.0078;14604 P000.0092;14726 P000.0071;14961 P000.0062;14832 P000.0076;15020 P000.0082;15203 P000.0072;15365 P000.0064"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05740 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (517595) 16777216, degreeTerms% "05740 1;05746 -1;16384 -1;17212 -1;17218 -1;18808 -1;18343 -1;19301 -1;22452 -1;23138 -1;18358 -1;22461 -1;19317 -1;23145 -1;25726 -1;26394 -1;26404 -1;27259 -1;24614 -1;25034 -1;25042 -1;27382 -1;27701 -1;28043 -1;28874 -1;29605 -1;27710 -1;28883 -1;28053 -1;29615 -1;29877 -1;30181 -1;30191 -1;30285 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05746 P000.0049;16384 P001.0367;17212 P001.0368;17218 P001.0369;18808 P001.0370;18343 R003.1120;19301 P001.0372;22452 P001.0373;23138 P001.0374;18358 P001.0435;22461 P001.0376;19317 P001.0377;23145 P001.0378;25726 R003.1121;26394 P001.0380;26404 P001.0431;27259 P001.0382;24614 P001.0383;25034 P001.0437;25042 P001.0385;27382 P001.0438;27701 P001.0387;28043 P001.0388;28874 P001.0389;29605 P001.0390;27710 P001.0391;28883 P001.0392;28053 P001.0393;29615 P001.0394;29877 P001.0395;30181 P001.0396;30191 P001.0397;30285 P001.0398"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05740 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-138783) 33554432, degreeTerms% "05740 1;05745 -1;16986 -1;17212 -1;18688 -1;18808 -1;19153 -1;19301 -1;23031 -1;23138 -1;22298 -1;22461 -1;23040 -1;23145 -1;26327 -1;26394 -1;27208 -1;27259 -1;24958 -1;25034 -1;27353 -1;27382 -1;27976 -1;28043 -1;29514 -1;29605 -1;28805 -1;28883 -1;29524 -1;29615 -1;30090 -1;30181 -1;30249 -1;30285 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05745 P000.0049;16986 P001.0399;17212 P001.0368;18688 P001.0400;18808 P001.0370;19153 P001.0401;19301 P001.0372;23031 P001.0402;23138 P001.0374;22298 P001.0403;22461 P001.0376;23040 P001.0404;23145 P001.0378;26327 P001.0405;26394 P001.0380;27208 P001.0406;27259 P001.0382;24958 P001.0407;25034 P001.0437;27353 P001.0408;27382 P001.0438;27976 P001.0409;28043 P001.0388;29514 P001.0410;29605 P001.0390;28805 P001.0411;28883 P001.0392;29524 P001.0412;29615 P001.0394;30090 P001.0413;30181 P001.0396;30249 P001.0414;30285 P001.0398"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05740 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1232587) 67108864, degreeTerms% "05740 1;05744 -1;16993 -1;17218 -1;18688 -1;18808 -1;22290 -1;22452 -1;23031 -1;23138 -1;19170 -1;19317 -1;23040 -1;23145 -1;26346 -1;26404 -1;27208 -1;27259 -1;24965 -1;25042 -1;27353 -1;27382 -1;28796 -1;28874 -1;29514 -1;29605 -1;28003 -1;28053 -1;29524 -1;29615 -1;30100 -1;30191 -1;30249 -1;30285 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05744 P000.0049;16993 P001.0415;17218 P001.0369;18688 P001.0400;18808 P001.0370;22290 P001.0416;22452 P001.0373;23031 P001.0402;23138 P001.0374;19170 P001.0417;19317 P001.0377;23040 P001.0404;23145 P001.0378;26346 P001.0418;26404 P001.0431;27208 P001.0406;27259 P001.0382;24965 P001.0419;25042 P001.0385;27353 P001.0408;27382 P001.0438;28796 P001.0420;28874 P001.0389;29514 P001.0410;29605 P001.0390;28003 P001.0421;28053 P001.0393;29524 P001.0412;29615 P001.0394;30100 P001.0422;30191 P001.0397;30249 P001.0414;30285 P001.0398"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05740 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-211863) 67108864, degreeTerms% "05740 1;05743 -1;18155 -1;18343 -1;19153 -1;19301 -1;22290 -1;22452 -1;23031 -1;23138 -1;25695 -1;25726 -1;26327 -1;26394 -1;26346 -1;26404 -1;27208 -1;27259 -1;27645 -1;27701 -1;27976 -1;28043 -1;28796 -1;28874 -1;29514 -1;29605 -1;29831 -1;29877 -1;30090 -1;30181 -1;30100 -1;30191 -1;30249 -1;30285 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05743 P000.0049;18155 P001.0423;18343 R003.1120;19153 P001.0401;19301 P001.0372;22290 P001.0416;22452 P001.0373;23031 P001.0402;23138 P001.0374;25695 P001.0424;25726 R003.1121;26327 P001.0405;26394 P001.0380;26346 P001.0418;26404 P001.0431;27208 P001.0406;27259 P001.0382;27645 P001.0425;27701 P001.0387;27976 P001.0409;28043 P001.0388;28796 P001.0420;28874 P001.0389;29514 P001.0410;29605 P001.0390;29831 P001.0426;29877 P001.0395;30090 P001.0413;30181 P001.0396;30100 P001.0422;30191 P001.0397;30249 P001.0414;30285 P001.0398"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05740 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-313701) 33554432, degreeTerms% "05740 1;05742 -1;18179 -1;18358 -1;22298 -1;22461 -1;19170 -1;19317 -1;23040 -1;23145 -1;25695 -1;25726 -1;26327 -1;26394 -1;26346 -1;26404 -1;27208 -1;27259 -1;27669 -1;27710 -1;28805 -1;28883 -1;28003 -1;28053 -1;29524 -1;29615 -1;29831 -1;29877 -1;30090 -1;30181 -1;30100 -1;30191 -1;30249 -1;30285 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05742 P000.0049;18179 P001.0427;18358 P001.0435;22298 P001.0403;22461 P001.0376;19170 P001.0417;19317 P001.0377;23040 P001.0404;23145 P001.0378;25695 P001.0424;25726 R003.1121;26327 P001.0405;26394 P001.0380;26346 P001.0418;26404 P001.0431;27208 P001.0406;27259 P001.0382;27669 P001.0428;27710 P001.0391;28805 P001.0411;28883 P001.0392;28003 P001.0421;28053 P001.0393;29524 P001.0412;29615 P001.0394;29831 P001.0426;29877 P001.0395;30090 P001.0413;30181 P001.0396;30100 P001.0422;30191 P001.0397;30249 P001.0414;30285 P001.0398"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06144
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06160

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05740 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1430753) 67108864, degreeTerms% "05740 1;05741 -1;24530 -1;24614 -1;24958 -1;25034 -1;24965 -1;25042 -1;27353 -1;27382 -1;27645 -1;27701 -1;27976 -1;28043 -1;28796 -1;28874 -1;29514 -1;29605 -1;27669 -1;27710 -1;28805 -1;28883 -1;28003 -1;28053 -1;29524 -1;29615 -1;29831 -1;29877 -1;30090 -1;30181 -1;30100 -1;30191 -1;30249 -1;30285 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05741 P000.0049;24530 P001.0429;24614 P001.0383;24958 P001.0407;25034 P001.0437;24965 P001.0419;25042 P001.0385;27353 P001.0408;27382 P001.0438;27645 P001.0425;27701 P001.0387;27976 P001.0409;28043 P001.0388;28796 P001.0420;28874 P001.0389;29514 P001.0410;29605 P001.0390;27669 P001.0428;27710 P001.0391;28805 P001.0411;28883 P001.0392;28003 P001.0421;28053 P001.0393;29524 P001.0412;29615 P001.0394;29831 P001.0426;29877 P001.0395;30090 P001.0413;30181 P001.0396;30100 P001.0422;30191 P001.0397;30249 P001.0414;30285 P001.0398"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02954 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1934423) 67108864, degreeTerms% "02954 1;02957 -1;05751 -1;07961 -2;10836 -1;10076 -2;11319 -2;13252 -2;14182 -2;14609 -1;14973 -2;15370 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02957 P000.0080;05751 P000.0049;07961 P000.0050;07961 P000.0051;10836 P000.0052;10076 P000.0091;11319 P000.0054;13252 P000.0055;14182 P000.0056;10076 P000.0083;13252 P000.0058;11319 P000.0059;14182 P000.0060;14609 P000.0092;14973 P000.0062;14973 P000.0082;15370 P000.0064"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02954 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-50289) 16777216, degreeTerms% "02954 1;02956 -1;06625 -1;07961 -1;10258 -1;10836 -1;10640 -1;11319 -1;13735 -2;14182 -2;12684 -1;13252 -1;14740 -1;14973 -1;15208 -1;15370 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02956 P000.0080;06625 P000.0065;07961 P000.0050;10258 P000.0066;10836 P000.0052;10640 P000.0067;11319 P000.0054;13735 P000.0068;14182 P000.0056;12684 P000.0069;13252 P000.0058;13735 P000.0070;14182 P000.0060;14740 P000.0071;14973 P000.0062;15208 P000.0072;15370 P000.0064"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02954 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-50289) 16777216, degreeTerms% "02954 1;02956 -1;06625 -1;07961 -1;10258 -1;10836 -1;12684 -1;13252 -1;13735 -2;14182 -2;10640 -1;11319 -1;14740 -1;14973 -1;15208 -1;15370 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02956 P000.0080;06625 P000.0065;07961 P000.0050;10258 P000.0066;10836 P000.0052;10640 P000.0067;11319 P000.0054;13735 P000.0068;14182 P000.0056;12684 P000.0069;13252 P000.0058;13735 P000.0070;14182 P000.0060;14740 P000.0071;14973 P000.0062;15208 P000.0072;15370 P000.0064"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02954 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (186695) 33554432, degreeTerms% "02954 1;02955 -1;08696 -1;10076 -1;10640 -1;11319 -1;12684 -1;13252 -1;13735 -1;14182 -1;13482 -1;14609 -1;14740 -2;14973 -2;15208 -1;15370 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02955 P000.0080;08696 P000.0077;10076 P000.0091;10640 P000.0067;11319 P000.0054;12684 P000.0074;13252 P000.0055;13735 P000.0068;14182 P000.0056;13482 P000.0078;14609 P000.0092;14740 P000.0071;14973 P000.0062;14740 P000.0076;14973 P000.0082;15208 P000.0072;15370 P000.0064"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02954 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (186695) 33554432, degreeTerms% "02954 1;02955 -1;08696 -1;10076 -1;12684 -1;13252 -1;10640 -1;11319 -1;13735 -1;14182 -1;13482 -1;14609 -1;14740 -2;14973 -2;15208 -1;15370 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02955 P000.0080;08696 P000.0077;10076 P000.0091;10640 P000.0067;11319 P000.0054;12684 P000.0074;13252 P000.0055;13735 P000.0068;14182 P000.0056;13482 P000.0078;14609 P000.0092;14740 P000.0071;14973 P000.0062;14740 P000.0076;14973 P000.0082;15208 P000.0072;15370 P000.0064"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05747 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-571351) 33554432, degreeTerms% "05747 1;05751 -1;16385 -1;17213 -2;18809 -1;18346 -2;19303 -2;22454 -2;23139 -2;25727 -1;26396 -2;27260 -1;24615 -1;25036 -2;27383 -1;27704 -2;28046 -2;28875 -2;29606 -2;29878 -1;30182 -2;30286 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05751 P000.0049;16385 P001.0367;17213 P001.0368;17213 P001.0369;18809 P001.0370;18346 R003.1120;19303 P001.0372;22454 P001.0373;23139 P001.0374;18346 P001.0435;22454 P001.0376;19303 P001.0377;23139 P001.0378;25727 R003.1121;26396 P001.0380;26396 P001.0431;27260 P001.0382;24615 P001.0383;25036 P001.0437;25036 R003.1122;27383 R003.1123;27704 P001.0387;28046 P001.0388;28875 P001.0389;29606 P001.0390;27704 P001.0432;28875 P001.0392;28046 P001.0433;29606 P001.0394;29878 P001.0395;30182 P001.0396;30182 P001.0397;30286 P001.0398"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05747 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (699475) 67108864, degreeTerms% "05747 1;05750 -1;16987 -1;17213 -1;18689 -1;18809 -1;19155 -1;19303 -1;23032 -2;23139 -2;22291 -1;22454 -1;26329 -1;26396 -1;27209 -1;27260 -1;24959 -1;25036 -1;27354 -1;27383 -1;27979 -1;28046 -1;29515 -2;29606 -2;28797 -1;28875 -1;30091 -1;30182 -1;30250 -1;30286 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05750 P001.0434;16987 P001.0399;17213 P001.0368;18689 P001.0400;18809 P001.0370;19155 P001.0401;19303 P001.0372;23032 P001.0402;23139 P001.0374;22291 P001.0403;22454 P001.0376;23032 P001.0404;23139 P001.0378;26329 P001.0405;26396 P001.0380;27209 P001.0406;27260 P001.0382;24959 P001.0407;25036 P001.0437;27354 P001.0408;27383 R003.1123;27979 P001.0409;28046 P001.0388;29515 P001.0410;29606 P001.0390;28797 P001.0411;28875 P001.0392;29515 P001.0412;29606 P001.0394;30091 P001.0413;30182 P001.0396;30250 P001.0414;30286 P001.0398"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05747 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (699475) 67108864, degreeTerms% "05747 1;05750 -1;16987 -1;17213 -1;18689 -1;18809 -1;22291 -1;22454 -1;23032 -2;23139 -2;19155 -1;19303 -1;26329 -1;26396 -1;27209 -1;27260 -1;24959 -1;25036 -1;27354 -1;27383 -1;28797 -1;28875 -1;29515 -2;29606 -2;27979 -1;28046 -1;30091 -1;30182 -1;30250 -1;30286 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05750 P001.0434;16987 P001.0399;17213 P001.0368;18689 P001.0400;18809 P001.0370;19155 P001.0401;19303 P001.0372;23032 P001.0402;23139 P001.0374;22291 P001.0403;22454 P001.0376;23032 P001.0404;23139 P001.0378;26329 P001.0405;26396 P001.0380;27209 P001.0406;27260 P001.0382;24959 P001.0407;25036 P001.0437;27354 P001.0408;27383 R003.1123;27979 P001.0409;28046 P001.0388;29515 P001.0410;29606 P001.0390;28797 P001.0411;28875 P001.0392;29515 P001.0412;29606 P001.0394;30091 P001.0413;30182 P001.0396;30250 P001.0414;30286 P001.0398"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05747 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (674559) 67108864, degreeTerms% "05747 1;05749 -1;18158 -1;18346 -1;19155 -1;19303 -1;22291 -1;22454 -1;23032 -1;23139 -1;25696 -1;25727 -1;26329 -2;26396 -2;27209 -1;27260 -1;27648 -1;27704 -1;27979 -1;28046 -1;28797 -1;28875 -1;29515 -1;29606 -1;29832 -1;29878 -1;30091 -2;30182 -2;30250 -1;30286 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05749 P001.0434;18158 P001.0423;18346 R003.1120;19155 P001.0401;19303 P001.0372;22291 P001.0416;22454 P001.0373;23032 P001.0402;23139 P001.0374;25696 P001.0424;25727 R003.1121;26329 P001.0405;26396 P001.0380;26329 P001.0418;26396 P001.0431;27209 P001.0406;27260 P001.0382;27648 P001.0425;27704 P001.0387;27979 P001.0409;28046 P001.0388;28797 P001.0420;28875 P001.0389;29515 P001.0410;29606 P001.0390;29832 P001.0426;29878 P001.0395;30091 P001.0413;30182 P001.0396;30091 P001.0422;30182 P001.0397;30250 P001.0414;30286 P001.0398"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05747 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (674559) 67108864, degreeTerms% "05747 1;05749 -1;18158 -1;18346 -1;22291 -1;22454 -1;19155 -1;19303 -1;23032 -1;23139 -1;25696 -1;25727 -1;26329 -2;26396 -2;27209 -1;27260 -1;27648 -1;27704 -1;28797 -1;28875 -1;27979 -1;28046 -1;29515 -1;29606 -1;29832 -1;29878 -1;30091 -2;30182 -2;30250 -1;30286 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05749 P001.0434;18158 P001.0423;18346 R003.1120;19155 P001.0401;19303 P001.0372;22291 P001.0416;22454 P001.0373;23032 P001.0402;23139 P001.0374;25696 P001.0424;25727 R003.1121;26329 P001.0405;26396 P001.0380;26329 P001.0418;26396 P001.0431;27209 P001.0406;27260 P001.0382;27648 P001.0425;27704 P001.0387;27979 P001.0409;28046 P001.0388;28797 P001.0420;28875 P001.0389;29515 P001.0410;29606 P001.0390;29832 P001.0426;29878 P001.0395;30091 P001.0413;30182 P001.0396;30091 P001.0422;30182 P001.0397;30250 P001.0414;30286 P001.0398"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05747 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (148625) 33554432, degreeTerms% "05747 1;05748 -1;24531 -1;24615 -1;24959 -2;25036 -2;27354 -1;27383 -1;27648 -2;27704 -2;27979 -2;28046 -2;28797 -2;28875 -2;29515 -2;29606 -2;29832 -1;29878 -1;30091 -2;30182 -2;30250 -1;30286 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05748 P000.0049;24531 P001.0429;24615 P001.0383;24959 P001.0407;25036 P001.0437;24959 P001.0419;25036 R003.1122;27354 P001.0408;27383 R003.1123;27648 P001.0425;27704 P001.0387;27979 P001.0409;28046 P001.0388;28797 P001.0420;28875 P001.0389;29515 P001.0410;29606 P001.0390;27648 P001.0428;27704 P001.0432;28797 P001.0411;28875 P001.0392;27979 P001.0421;28046 P001.0433;29515 P001.0412;29606 P001.0394;29832 P001.0426;29878 P001.0395;30091 P001.0413;30182 P001.0396;30091 P001.0422;30182 P001.0397;30250 P001.0414;30286 P001.0398"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05752 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-46473) 33554432, degreeTerms% "05752 1;05758 -1;16386 -1;17214 -1;17220 -1;18810 -1;18348 -1;19304 -1;22455 -1;23140 -1;18360 -1;22462 -1;19318 -1;23146 -1;25729 -1;26397 -1;26405 -1;27261 -1;24610 -1;25035 -1;25036 -1;27383 -1;27703 -1;28045 -1;28876 -1;29607 -1;27711 -1;28884 -1;28054 -1;29616 -1;29879 -1;30183 -1;30192 -1;30287 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05758 P000.0049;16386 P001.0367;17214 P001.0368;17220 P001.0369;18810 P001.0370;18348 R003.1120;19304 P001.0372;22455 P001.0373;23140 P001.0374;18360 P001.0435;22462 P001.0376;19318 P001.0377;23146 P001.0378;25729 R003.1121;26397 P001.0380;26405 P001.0431;27261 P001.0382;24610 P001.0383;25035 P001.0384;25036 P001.0385;27383 P001.0386;27703 P001.0387;28045 P001.0388;28876 P001.0389;29607 P001.0390;27711 P001.0432;28884 P001.0392;28054 P001.0433;29616 P001.0394;29879 P001.0395;30183 P001.0396;30192 P001.0397;30287 P001.0398"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05752 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-159155) 67108864, degreeTerms% "05752 1;05757 -1;16988 -1;17214 -1;18690 -1;18810 -1;19156 -1;19304 -1;23033 -1;23140 -1;22299 -1;22462 -1;23041 -1;23146 -1;26330 -1;26397 -1;27210 -1;27261 -1;24951 -1;25035 -1;27348 -1;27383 -1;27978 -1;28045 -1;29516 -1;29607 -1;28806 -1;28884 -1;29525 -1;29616 -1;30092 -1;30183 -1;30251 -1;30287 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05757 P000.0049;16988 P001.0399;17214 P001.0368;18690 P001.0400;18810 P001.0370;19156 P001.0401;19304 P001.0372;23033 P001.0402;23140 P001.0374;22299 P001.0403;22462 P001.0376;23041 P001.0404;23146 P001.0378;26330 P001.0405;26397 P001.0380;27210 P001.0406;27261 P001.0382;24951 P001.0407;25035 P001.0384;27348 P001.0408;27383 P001.0386;27978 P001.0409;28045 P001.0388;29516 P001.0410;29607 P001.0390;28806 P001.0411;28884 P001.0392;29525 P001.0412;29616 P001.0394;30092 P001.0413;30183 P001.0396;30251 P001.0414;30287 P001.0398"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05752 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-690693) 33554432, degreeTerms% "05752 1;05756 -1;16994 -1;17220 -1;18690 -1;18810 -1;22292 -1;22455 -1;23033 -1;23140 -1;19171 -1;19318 -1;23041 -1;23146 -1;26347 -1;26405 -1;27210 -1;27261 -1;24952 -1;25036 -1;27348 -1;27383 -1;28798 -1;28876 -1;29516 -1;29607 -1;27996 -1;28054 -1;29525 -1;29616 -1;30101 -1;30192 -1;30251 -1;30287 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05756 P000.0049;16994 P001.0415;17220 P001.0369;18690 P001.0400;18810 P001.0370;22292 P001.0416;22455 P001.0373;23033 P001.0402;23140 P001.0374;19171 P001.0417;19318 P001.0377;23041 P001.0404;23146 P001.0378;26347 P001.0418;26405 P001.0431;27210 P001.0406;27261 P001.0382;24952 P001.0419;25036 P001.0385;27348 P001.0408;27383 P001.0386;28798 P001.0420;28876 P001.0389;29516 P001.0410;29607 P001.0390;27996 P001.0421;28054 P001.0433;29525 P001.0412;29616 P001.0394;30101 P001.0422;30192 P001.0397;30251 P001.0414;30287 P001.0398"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05752 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-931659) 67108864, degreeTerms% "05752 1;05755 -1;18159 -1;18348 -1;19156 -1;19304 -1;22292 -1;22455 -1;23033 -1;23140 -1;25699 -1;25729 -1;26330 -1;26397 -1;26347 -1;26405 -1;27210 -1;27261 -1;27647 -1;27703 -1;27978 -1;28045 -1;28798 -1;28876 -1;29516 -1;29607 -1;29833 -1;29879 -1;30092 -1;30183 -1;30101 -1;30192 -1;30251 -1;30287 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05755 P000.0049;18159 P001.0423;18348 R003.1120;19156 P001.0401;19304 P001.0372;22292 P001.0416;22455 P001.0373;23033 P001.0402;23140 P001.0374;25699 P001.0424;25729 R003.1121;26330 P001.0405;26397 P001.0380;26347 P001.0418;26405 P001.0431;27210 P001.0406;27261 P001.0382;27647 P001.0425;27703 P001.0387;27978 P001.0409;28045 P001.0388;28798 P001.0420;28876 P001.0389;29516 P001.0410;29607 P001.0390;29833 P001.0426;29879 P001.0395;30092 P001.0413;30183 P001.0396;30101 P001.0422;30192 P001.0397;30251 P001.0414;30287 P001.0398"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06160
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06176

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05752 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1600621) 67108864, degreeTerms% "05752 1;05754 -1;18180 -1;18360 -1;22299 -1;22462 -1;19171 -1;19318 -1;23041 -1;23146 -1;25699 -1;25729 -1;26330 -1;26397 -1;26347 -1;26405 -1;27210 -1;27261 -1;27663 -1;27711 -1;28806 -1;28884 -1;27996 -1;28054 -1;29525 -1;29616 -1;29833 -1;29879 -1;30092 -1;30183 -1;30101 -1;30192 -1;30251 -1;30287 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05754 P000.0049;18180 P001.0427;18360 P001.0435;22299 P001.0403;22462 P001.0376;19171 P001.0417;19318 P001.0377;23041 P001.0404;23146 P001.0378;25699 P001.0424;25729 R003.1121;26330 P001.0405;26397 P001.0380;26347 P001.0418;26405 P001.0431;27210 P001.0406;27261 P001.0382;27663 P001.0428;27711 P001.0432;28806 P001.0411;28884 P001.0392;27996 P001.0421;28054 P001.0433;29525 P001.0412;29616 P001.0394;29833 P001.0426;29879 P001.0395;30092 P001.0413;30183 P001.0396;30101 P001.0422;30192 P001.0397;30251 P001.0414;30287 P001.0398"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05752 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (483151) 33554432, degreeTerms% "05752 1;05753 -1;24526 -1;24610 -1;24951 -1;25035 -1;24952 -1;25036 -1;27348 -1;27383 -1;27647 -1;27703 -1;27978 -1;28045 -1;28798 -1;28876 -1;29516 -1;29607 -1;27663 -1;27711 -1;28806 -1;28884 -1;27996 -1;28054 -1;29525 -1;29616 -1;29833 -1;29879 -1;30092 -1;30183 -1;30101 -1;30192 -1;30251 -1;30287 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05753 P000.0049;24526 P001.0429;24610 P001.0383;24951 P001.0407;25035 P001.0384;24952 P001.0419;25036 P001.0385;27348 P001.0408;27383 P001.0386;27647 P001.0425;27703 P001.0387;27978 P001.0409;28045 P001.0388;28798 P001.0420;28876 P001.0389;29516 P001.0410;29607 P001.0390;27663 P001.0428;27711 P001.0432;28806 P001.0411;28884 P001.0392;27996 P001.0421;28054 P001.0433;29525 P001.0412;29616 P001.0394;29833 P001.0426;29879 P001.0395;30092 P001.0413;30183 P001.0396;30101 P001.0422;30192 P001.0397;30251 P001.0414;30287 P001.0398"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02973 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1726643) 33554432, degreeTerms% "02973 1;02978 -1;05765 -1;07967 -1;08000 -1;10843 -1;10104 -1;11326 -1;13259 -1;14189 -1;10170 -1;13299 -1;11407 -1;14221 -1;14633 -1;14987 -1;15032 -1;15387 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02978 P000.0048;05765 P000.0049;07967 P000.0050;08000 P000.0051;10843 P000.0052;10104 P000.0091;11326 P000.0054;13259 P000.0055;14189 P000.0056;10170 P000.0083;13299 P000.0058;11407 P000.0059;14221 P000.0060;14633 P000.0084;14987 P000.0062;15032 P000.0082;15387 P000.0064"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02973 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-568541) 33554432, degreeTerms% "02973 1;02977 -1;06492 -1;07967 -1;10244 -1;10843 -1;10500 -1;11326 -1;13692 -1;14189 -1;12700 -1;13299 -1;13699 -1;14221 -1;14751 -1;14987 -1;15225 -1;15387 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02977 P000.0048;06492 P000.0065;07967 P000.0050;10244 P000.0093;10843 P000.0052;10500 P000.0067;11326 P000.0054;13692 P000.0088;14189 P000.0056;12700 P000.0089;13299 P000.0058;13699 P000.0094;14221 P000.0060;14751 P000.0071;14987 P000.0062;15225 P000.0072;15387 P000.0064"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02973 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-505229) 67108864, degreeTerms% "02973 1;02976 -1;06499 -1;08000 -1;10244 -1;10843 -1;12688 -1;13259 -1;13692 -1;14189 -1;10514 -1;11407 -1;13699 -1;14221 -1;14836 -1;15032 -1;15225 -1;15387 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02976 P000.0048;06499 P000.0073;08000 P000.0051;10244 P000.0093;10843 P000.0052;12688 P000.0095;13259 P000.0055;13692 P000.0088;14189 P000.0056;10514 P000.0075;11407 P000.0059;13699 P000.0094;14221 P000.0060;14836 P000.0096;15032 P000.0082;15225 P000.0072;15387 P000.0064"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02973 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-158193) 2097152, degreeTerms% "02973 1;02975 -1;08703 -1;10104 -1;10500 -1;11326 -1;12688 -1;13259 -1;13692 -1;14189 -1;13516 -1;14633 -1;14751 -1;14987 -1;14836 -1;15032 -1;15225 -1;15387 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02975 P000.0048;08703 P000.0077;10104 P000.0091;10500 P000.0067;11326 P000.0054;12688 P000.0095;13259 P000.0055;13692 P000.0088;14189 P000.0056;13516 P000.0078;14633 P000.0084;14751 P000.0071;14987 P000.0062;14836 P000.0096;15032 P000.0082;15225 P000.0072;15387 P000.0064"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02973 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1064503) 67108864, degreeTerms% "02973 1;02974 -1;08878 -1;10170 -1;12700 -1;13299 -1;10514 -1;11407 -1;13699 -1;14221 -1;13516 -1;14633 -1;14751 -1;14987 -1;14836 -1;15032 -1;15225 -1;15387 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02974 P000.0048;08878 P000.0079;10170 P000.0083;12700 P000.0089;13299 P000.0058;10514 P000.0075;11407 P000.0059;13699 P000.0094;14221 P000.0060;13516 P000.0078;14633 P000.0084;14751 P000.0071;14987 P000.0062;14836 P000.0096;15032 P000.0082;15225 P000.0072;15387 P000.0064"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05759 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1192915) 33554432, degreeTerms% "05759 1;05765 -1;16387 -1;17215 -1;17221 -1;18811 -1;18351 -1;19305 -1;22456 -1;23141 -1;18363 -1;22463 -1;19319 -1;23147 -1;25732 -1;26399 -1;26407 -1;27266 -1;24616 -1;25038 -1;25043 -1;27385 -1;27705 -1;28048 -1;28880 -1;29612 -1;27714 -1;28888 -1;28058 -1;29621 -1;29883 -1;30188 -1;30197 -1;30291 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05765 P000.0049;16387 P001.0367;17215 P001.0368;17221 P001.0369;18811 P001.0370;18351 R003.1120;19305 P001.0372;22456 P001.0373;23141 P001.0374;18363 P001.0435;22463 P001.0376;19319 P001.0377;23147 P001.0378;25732 P001.0436;26399 P001.0380;26407 P001.0431;27266 P001.0382;24616 P001.0383;25038 P001.0437;25043 P001.0385;27385 P001.0438;27705 P001.0387;28048 P001.0388;28880 P001.0389;29612 P001.0390;27714 P001.0391;28888 P001.0392;28058 P001.0393;29621 P001.0394;29883 P001.0395;30188 P001.0396;30197 P001.0397;30291 P001.0398"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05759 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2016049) 67108864, degreeTerms% "05759 1;05764 -1;16989 -1;17215 -1;18691 -1;18811 -1;19157 -1;19305 -1;23034 -1;23141 -1;22300 -1;22463 -1;23042 -1;23147 -1;26332 -1;26399 -1;27215 -1;27266 -1;24960 -1;25038 -1;27355 -1;27385 -1;27981 -1;28048 -1;29521 -1;29612 -1;28810 -1;28888 -1;29530 -1;29621 -1;30097 -1;30188 -1;30255 -1;30291 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05764 P000.0049;16989 P001.0399;17215 P001.0368;18691 P001.0400;18811 P001.0370;19157 P001.0401;19305 P001.0372;23034 P001.0402;23141 P001.0374;22300 P001.0403;22463 P001.0376;23042 P001.0404;23147 P001.0378;26332 P001.0405;26399 P001.0380;27215 P001.0406;27266 P001.0382;24960 P001.0407;25038 P001.0437;27355 P001.0408;27385 P001.0438;27981 P001.0409;28048 P001.0388;29521 P001.0410;29612 P001.0390;28810 P001.0411;28888 P001.0392;29530 P001.0412;29621 P001.0394;30097 P001.0413;30188 P001.0396;30255 P001.0414;30291 P001.0398"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05759 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-7039) 33554432, degreeTerms% "05759 1;05763 -1;16995 -1;17221 -1;18691 -1;18811 -1;22293 -1;22456 -1;23034 -1;23141 -1;19172 -1;19319 -1;23042 -1;23147 -1;26349 -1;26407 -1;27215 -1;27266 -1;24966 -1;25043 -1;27355 -1;27385 -1;28802 -1;28880 -1;29521 -1;29612 -1;28005 -1;28058 -1;29530 -1;29621 -1;30106 -1;30197 -1;30255 -1;30291 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05763 P000.0049;16995 P001.0415;17221 P001.0369;18691 P001.0400;18811 P001.0370;22293 P001.0416;22456 P001.0373;23034 P001.0402;23141 P001.0374;19172 P001.0417;19319 P001.0377;23042 P001.0404;23147 P001.0378;26349 P001.0418;26407 P001.0431;27215 P001.0406;27266 P001.0382;24966 P001.0419;25043 P001.0385;27355 P001.0408;27385 P001.0438;28802 P001.0420;28880 P001.0389;29521 P001.0410;29612 P001.0390;28005 P001.0421;28058 P001.0393;29530 P001.0412;29621 P001.0394;30106 P001.0422;30197 P001.0397;30255 P001.0414;30291 P001.0398"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05759 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-962745) 16777216, degreeTerms% "05759 1;05762 -1;18162 -1;18351 -1;19157 -1;19305 -1;22293 -1;22456 -1;23034 -1;23141 -1;25704 -1;25732 -1;26332 -1;26399 -1;26349 -1;26407 -1;27215 -1;27266 -1;27649 -1;27705 -1;27981 -1;28048 -1;28802 -1;28880 -1;29521 -1;29612 -1;29837 -1;29883 -1;30097 -1;30188 -1;30106 -1;30197 -1;30255 -1;30291 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05762 P000.0049;18162 P001.0423;18351 R003.1120;19157 P001.0401;19305 P001.0372;22293 P001.0416;22456 P001.0373;23034 P001.0402;23141 P001.0374;25704 P001.0424;25732 P001.0436;26332 P001.0405;26399 P001.0380;26349 P001.0418;26407 P001.0431;27215 P001.0406;27266 P001.0382;27649 P001.0425;27705 P001.0387;27981 P001.0409;28048 P001.0388;28802 P001.0420;28880 P001.0389;29521 P001.0410;29612 P001.0390;29837 P001.0426;29883 P001.0395;30097 P001.0413;30188 P001.0396;30106 P001.0422;30197 P001.0397;30255 P001.0414;30291 P001.0398"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05759 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3604405) 67108864, degreeTerms% "05759 1;05761 -1;18183 -1;18363 -1;22300 -1;22463 -1;19172 -1;19319 -1;23042 -1;23147 -1;25704 -1;25732 -1;26332 -1;26399 -1;26349 -1;26407 -1;27215 -1;27266 -1;27670 -1;27714 -1;28810 -1;28888 -1;28005 -1;28058 -1;29530 -1;29621 -1;29837 -1;29883 -1;30097 -1;30188 -1;30106 -1;30197 -1;30255 -1;30291 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05761 P000.0049;18183 P001.0427;18363 P001.0435;22300 P001.0403;22463 P001.0376;19172 P001.0417;19319 P001.0377;23042 P001.0404;23147 P001.0378;25704 P001.0424;25732 P001.0436;26332 P001.0405;26399 P001.0380;26349 P001.0418;26407 P001.0431;27215 P001.0406;27266 P001.0382;27670 P001.0428;27714 P001.0391;28810 P001.0411;28888 P001.0392;28005 P001.0421;28058 P001.0393;29530 P001.0412;29621 P001.0394;29837 P001.0426;29883 P001.0395;30097 P001.0413;30188 P001.0396;30106 P001.0422;30197 P001.0397;30255 P001.0414;30291 P001.0398"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05759 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1734799) 67108864, degreeTerms% "05759 1;05760 -1;24532 -1;24616 -1;24960 -1;25038 -1;24966 -1;25043 -1;27355 -1;27385 -1;27649 -1;27705 -1;27981 -1;28048 -1;28802 -1;28880 -1;29521 -1;29612 -1;27670 -1;27714 -1;28810 -1;28888 -1;28005 -1;28058 -1;29530 -1;29621 -1;29837 -1;29883 -1;30097 -1;30188 -1;30106 -1;30197 -1;30255 -1;30291 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05760 P000.0049;24532 P001.0429;24616 P001.0383;24960 P001.0407;25038 P001.0437;24966 P001.0419;25043 P001.0385;27355 P001.0408;27385 P001.0438;27649 P001.0425;27705 P001.0387;27981 P001.0409;28048 P001.0388;28802 P001.0420;28880 P001.0389;29521 P001.0410;29612 P001.0390;27670 P001.0428;27714 P001.0391;28810 P001.0411;28888 P001.0392;28005 P001.0421;28058 P001.0393;29530 P001.0412;29621 P001.0394;29837 P001.0426;29883 P001.0395;30097 P001.0413;30188 P001.0396;30106 P001.0422;30197 P001.0397;30255 P001.0414;30291 P001.0398"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02994 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3240567) 67108864, degreeTerms% "02994 1;02999 -1;05772 -1;07974 -1;08021 -1;10857 -1;10111 -1;11332 -1;13266 -1;14195 -1;10156 -1;13312 -1;11420 -1;14240 -1;14626 -1;14994 -1;15044 -1;15394 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02999 P000.0048;05772 P000.0049;07974 P000.0050;08021 P000.0051;10857 P000.0052;10111 P000.0091;11332 P000.0054;13266 P000.0055;14195 P000.0056;10156 P000.0083;13312 P000.0058;11420 P000.0059;14240 P000.0060;14626 P000.0092;14994 P000.0062;15044 P000.0082;15394 P000.0064"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02994 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-133087) 33554432, degreeTerms% "02994 1;02998 -1;06534 -1;07974 -1;10270 -1;10857 -1;10591 -1;11332 -1;13747 -1;14195 -1;12636 -1;13312 -1;13794 -1;14240 -1;14758 -1;14994 -1;15232 -1;15394 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02998 P000.0048;06534 P000.0065;07974 P000.0050;10270 P000.0066;10857 P000.0052;10591 P000.0067;11332 P000.0054;13747 P000.0068;14195 P000.0056;12636 P000.0089;13312 P000.0058;13794 P000.0070;14240 P000.0060;14758 P000.0071;14994 P000.0062;15232 P000.0072;15394 P000.0064"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02994 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1147295) 67108864, degreeTerms% "02994 1;02997 -1;06646 -1;08021 -1;10270 -1;10857 -1;12695 -1;13266 -1;13747 -1;14195 -1;10696 -1;11420 -1;13794 -1;14240 -1;14857 -1;15044 -1;15232 -1;15394 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02997 P000.0048;06646 P000.0073;08021 P000.0051;10270 P000.0066;10857 P000.0052;12695 P000.0074;13266 P000.0055;13747 P000.0068;14195 P000.0056;10696 P000.0075;11420 P000.0059;13794 P000.0070;14240 P000.0060;14857 P000.0076;15044 P000.0082;15232 P000.0072;15394 P000.0064"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows06176
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06192

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02994 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1506143) 16777216, degreeTerms% "02994 1;02996 -1;08710 -1;10111 -1;10591 -1;11332 -1;12695 -1;13266 -1;13747 -1;14195 -1;13488 -1;14626 -1;14758 -1;14994 -1;14857 -1;15044 -1;15232 -1;15394 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02996 P000.0048;08710 P000.0077;10111 P000.0091;10591 P000.0067;11332 P000.0054;12695 P000.0074;13266 P000.0055;13747 P000.0068;14195 P000.0056;13488 P000.0078;14626 P000.0092;14758 P000.0071;14994 P000.0062;14857 P000.0076;15044 P000.0082;15232 P000.0072;15394 P000.0064"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02994 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-487535) 33554432, degreeTerms% "02994 1;02995 -1;08745 -1;10156 -1;12636 -1;13312 -1;10696 -1;11420 -1;13794 -1;14240 -1;13488 -1;14626 -1;14758 -1;14994 -1;14857 -1;15044 -1;15232 -1;15394 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02995 P000.0048;08745 P000.0079;10156 P000.0083;12636 P000.0089;13312 P000.0058;10696 P000.0075;11420 P000.0059;13794 P000.0070;14240 P000.0060;13488 P000.0078;14626 P000.0092;14758 P000.0071;14994 P000.0062;14857 P000.0076;15044 P000.0082;15232 P000.0072;15394 P000.0064"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05766 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (17475) 8388608, degreeTerms% "05766 1;05772 -1;16388 -1;17216 -1;17224 -1;18813 -1;18352 -1;19306 -1;22457 -1;23142 -1;18361 -1;22465 -1;19321 -1;23150 -1;25731 -1;26400 -1;26409 -1;27267 -1;24617 -1;25039 -1;25045 -1;27386 -1;27706 -1;28049 -1;28881 -1;29613 -1;27716 -1;28890 -1;28060 -1;29623 -1;29884 -1;30189 -1;30199 -1;30292 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05772 P000.0049;16388 P001.0367;17216 P001.0368;17224 P001.0369;18813 P001.0370;18352 R003.1120;19306 P001.0372;22457 P001.0373;23142 P001.0374;18361 P001.0435;22465 P001.0376;19321 P001.0377;23150 P001.0378;25731 R003.1121;26400 P001.0380;26409 P001.0431;27267 P001.0382;24617 P001.0383;25039 P001.0437;25045 P001.0385;27386 P001.0438;27706 P001.0387;28049 P001.0388;28881 P001.0389;29613 P001.0390;27716 P001.0391;28890 P001.0392;28060 P001.0393;29623 P001.0394;29884 P001.0395;30189 P001.0396;30199 P001.0397;30292 P001.0398"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05766 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (57739) 4194304, degreeTerms% "05766 1;05771 -1;16990 -1;17216 -1;18693 -1;18813 -1;19159 -1;19306 -1;23036 -1;23142 -1;22302 -1;22465 -1;23046 -1;23150 -1;26333 -1;26400 -1;27216 -1;27267 -1;24962 -1;25039 -1;27357 -1;27386 -1;27982 -1;28049 -1;29522 -1;29613 -1;28812 -1;28890 -1;29532 -1;29623 -1;30098 -1;30189 -1;30256 -1;30292 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05771 P000.0049;16990 P001.0399;17216 P001.0368;18693 P001.0400;18813 P001.0370;19159 P001.0401;19306 P001.0372;23036 P001.0402;23142 P001.0374;22302 P001.0403;22465 P001.0376;23046 P001.0404;23150 P001.0378;26333 P001.0405;26400 P001.0380;27216 P001.0406;27267 P001.0382;24962 P001.0407;25039 P001.0437;27357 P001.0408;27386 P001.0438;27982 P001.0409;28049 P001.0388;29522 P001.0410;29613 P001.0390;28812 P001.0411;28890 P001.0392;29532 P001.0412;29623 P001.0394;30098 P001.0413;30189 P001.0396;30256 P001.0414;30292 P001.0398"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05766 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-73315) 33554432, degreeTerms% "05766 1;05770 -1;16998 -1;17224 -1;18693 -1;18813 -1;22294 -1;22457 -1;23036 -1;23142 -1;19175 -1;19321 -1;23046 -1;23150 -1;26353 -1;26409 -1;27216 -1;27267 -1;24969 -1;25045 -1;27357 -1;27386 -1;28803 -1;28881 -1;29522 -1;29613 -1;28009 -1;28060 -1;29532 -1;29623 -1;30108 -1;30199 -1;30256 -1;30292 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05770 P000.0049;16998 P001.0415;17224 P001.0369;18693 P001.0400;18813 P001.0370;22294 P001.0416;22457 P001.0373;23036 P001.0402;23142 P001.0374;19175 P001.0417;19321 P001.0377;23046 P001.0404;23150 P001.0378;26353 P001.0418;26409 P001.0431;27216 P001.0406;27267 P001.0382;24969 P001.0419;25045 P001.0385;27357 P001.0408;27386 P001.0438;28803 P001.0420;28881 P001.0389;29522 P001.0410;29613 P001.0390;28009 P001.0421;28060 P001.0393;29532 P001.0412;29623 P001.0394;30108 P001.0422;30199 P001.0397;30256 P001.0414;30292 P001.0398"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05766 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (23481) 33554432, degreeTerms% "05766 1;05769 -1;18163 -1;18352 -1;19159 -1;19306 -1;22294 -1;22457 -1;23036 -1;23142 -1;25702 -1;25731 -1;26333 -1;26400 -1;26353 -1;26409 -1;27216 -1;27267 -1;27650 -1;27706 -1;27982 -1;28049 -1;28803 -1;28881 -1;29522 -1;29613 -1;29838 -1;29884 -1;30098 -1;30189 -1;30108 -1;30199 -1;30256 -1;30292 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05769 P000.0049;18163 P001.0423;18352 R003.1120;19159 P001.0401;19306 P001.0372;22294 P001.0416;22457 P001.0373;23036 P001.0402;23142 P001.0374;25702 P001.0424;25731 R003.1121;26333 P001.0405;26400 P001.0380;26353 P001.0418;26409 P001.0431;27216 P001.0406;27267 P001.0382;27650 P001.0425;27706 P001.0387;27982 P001.0409;28049 P001.0388;28803 P001.0420;28881 P001.0389;29522 P001.0410;29613 P001.0390;29838 P001.0426;29884 P001.0395;30098 P001.0413;30189 P001.0396;30108 P001.0422;30199 P001.0397;30256 P001.0414;30292 P001.0398"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05766 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-338077) 16777216, degreeTerms% "05766 1;05768 -1;18181 -1;18361 -1;22302 -1;22465 -1;19175 -1;19321 -1;23046 -1;23150 -1;25702 -1;25731 -1;26333 -1;26400 -1;26353 -1;26409 -1;27216 -1;27267 -1;27674 -1;27716 -1;28812 -1;28890 -1;28009 -1;28060 -1;29532 -1;29623 -1;29838 -1;29884 -1;30098 -1;30189 -1;30108 -1;30199 -1;30256 -1;30292 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05768 P000.0049;18181 P001.0427;18361 P001.0435;22302 P001.0403;22465 P001.0376;19175 P001.0417;19321 P001.0377;23046 P001.0404;23150 P001.0378;25702 P001.0424;25731 R003.1121;26333 P001.0405;26400 P001.0380;26353 P001.0418;26409 P001.0431;27216 P001.0406;27267 P001.0382;27674 P001.0428;27716 P001.0391;28812 P001.0411;28890 P001.0392;28009 P001.0421;28060 P001.0393;29532 P001.0412;29623 P001.0394;29838 P001.0426;29884 P001.0395;30098 P001.0413;30189 P001.0396;30108 P001.0422;30199 P001.0397;30256 P001.0414;30292 P001.0398"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05766 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-500437) 33554432, degreeTerms% "05766 1;05767 -1;24533 -1;24617 -1;24962 -1;25039 -1;24969 -1;25045 -1;27357 -1;27386 -1;27650 -1;27706 -1;27982 -1;28049 -1;28803 -1;28881 -1;29522 -1;29613 -1;27674 -1;27716 -1;28812 -1;28890 -1;28009 -1;28060 -1;29532 -1;29623 -1;29838 -1;29884 -1;30098 -1;30189 -1;30108 -1;30199 -1;30256 -1;30292 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05767 P000.0049;24533 P001.0429;24617 P001.0383;24962 P001.0407;25039 P001.0437;24969 P001.0419;25045 P001.0385;27357 P001.0408;27386 P001.0438;27650 P001.0425;27706 P001.0387;27982 P001.0409;28049 P001.0388;28803 P001.0420;28881 P001.0389;29522 P001.0410;29613 P001.0390;27674 P001.0428;27716 P001.0391;28812 P001.0411;28890 P001.0392;28009 P001.0421;28060 P001.0393;29532 P001.0412;29623 P001.0394;29838 P001.0426;29884 P001.0395;30098 P001.0413;30189 P001.0396;30108 P001.0422;30199 P001.0397;30256 P001.0414;30292 P001.0398"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03015 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-93131) 8388608, degreeTerms% "03015 1;03020 -1;05779 -1;07980 -1;08007 -1;10871 -1;10090 -1;11339 -1;13273 -1;14208 -1;10177 -1;13305 -1;11413 -1;14227 -1;14621 -1;15015 -1;15039 -1;15401 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03020 P000.0048;05779 P000.0049;07980 P000.0050;08007 P000.0051;10871 P000.0052;10090 P000.0091;11339 P000.0054;13273 P000.0055;14208 P000.0056;10177 P000.0083;13305 P000.0058;11413 P000.0059;14227 P000.0060;14621 P000.0092;15015 P000.0062;15039 P000.0082;15401 P000.0064"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03015 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-435885) 67108864, degreeTerms% "03015 1;03019 -1;06632 -1;07980 -1;10274 -1;10871 -1;10647 -1;11339 -1;13761 -1;14208 -1;12723 -1;13305 -1;13780 -1;14227 -1;14779 -1;15015 -1;15239 -1;15401 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03019 P000.0048;06632 P000.0065;07980 P000.0050;10274 P000.0097;10871 P000.0052;10647 P000.0067;11339 P000.0054;13761 P000.0068;14208 P000.0056;12723 P000.0069;13305 P000.0058;13780 P000.0094;14227 P000.0060;14779 P000.0071;15015 P000.0062;15239 P000.0072;15401 P000.0064"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03015 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-214413) 33554432, degreeTerms% "03015 1;03018 -1;06541 -1;08007 -1;10274 -1;10871 -1;12618 -1;13273 -1;13761 -1;14208 -1;10605 -1;11413 -1;13780 -1;14227 -1;14799 -1;15039 -1;15239 -1;15401 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03018 P000.0048;06541 P000.0073;08007 P000.0051;10274 P000.0097;10871 P000.0052;12618 P000.0095;13273 P000.0055;13761 P000.0068;14208 P000.0056;10605 P000.0075;11413 P000.0059;13780 P000.0094;14227 P000.0060;14799 P000.0096;15039 P000.0082;15239 P000.0072;15401 P000.0064"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03015 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1362589) 67108864, degreeTerms% "03015 1;03017 -1;08668 -1;10090 -1;10647 -1;11339 -1;12618 -1;13273 -1;13761 -1;14208 -1;13469 -1;14621 -1;14779 -1;15015 -1;14799 -1;15039 -1;15239 -1;15401 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03017 P000.0048;08668 P000.0077;10090 P000.0091;10647 P000.0067;11339 P000.0054;12618 P000.0095;13273 P000.0055;13761 P000.0068;14208 P000.0056;13469 P000.0078;14621 P000.0092;14779 P000.0071;15015 P000.0062;14799 P000.0096;15039 P000.0082;15239 P000.0072;15401 P000.0064"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03015 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1731857) 67108864, degreeTerms% "03015 1;03016 -1;08885 -1;10177 -1;12723 -1;13305 -1;10605 -1;11413 -1;13780 -1;14227 -1;13469 -1;14621 -1;14779 -1;15015 -1;14799 -1;15039 -1;15239 -1;15401 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03016 P000.0048;08885 P000.0079;10177 P000.0083;12723 P000.0069;13305 P000.0058;10605 P000.0075;11413 P000.0059;13780 P000.0094;14227 P000.0060;13469 P000.0078;14621 P000.0092;14779 P000.0071;15015 P000.0062;14799 P000.0096;15039 P000.0082;15239 P000.0072;15401 P000.0064"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05773 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1085871) 67108864, degreeTerms% "05773 1;05779 -1;16389 -1;17217 -1;17222 -1;18815 -1;18349 -1;19307 -1;22458 -1;23144 -1;18364 -1;22464 -1;19320 -1;23148 -1;25730 -1;26403 -1;26408 -1;27268 -1;24618 -1;25041 -1;25044 -1;27387 -1;27709 -1;28052 -1;28882 -1;29614 -1;27715 -1;28889 -1;28059 -1;29622 -1;29885 -1;30190 -1;30198 -1;30293 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05779 P000.0049;16389 P001.0367;17217 P001.0368;17222 P001.0369;18815 P001.0370;18349 R003.1120;19307 P001.0372;22458 P001.0373;23144 P001.0374;18364 P001.0435;22464 P001.0376;19320 P001.0377;23148 P001.0378;25730 R003.1121;26403 P001.0380;26408 P001.0431;27268 P001.0382;24618 P001.0383;25041 P001.0437;25044 P001.0385;27387 P001.0438;27709 P001.0387;28052 P001.0388;28882 P001.0389;29614 P001.0390;27715 P001.0391;28889 P001.0392;28059 P001.0393;29622 P001.0394;29885 P001.0395;30190 P001.0396;30198 P001.0397;30293 P001.0398"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05773 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2357) 8388608, degreeTerms% "05773 1;05778 -1;16992 -1;17217 -1;18695 -1;18815 -1;19160 -1;19307 -1;23038 -1;23144 -1;22301 -1;22464 -1;23044 -1;23148 -1;26336 -1;26403 -1;27217 -1;27268 -1;24963 -1;25041 -1;27359 -1;27387 -1;27985 -1;28052 -1;29523 -1;29614 -1;28811 -1;28889 -1;29531 -1;29622 -1;30099 -1;30190 -1;30257 -1;30293 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05778 P000.0049;16992 P001.0399;17217 P001.0368;18695 P001.0400;18815 P001.0370;19160 P001.0401;19307 P001.0372;23038 P001.0402;23144 P001.0374;22301 P001.0403;22464 P001.0376;23044 P001.0404;23148 P001.0378;26336 P001.0405;26403 P001.0380;27217 P001.0406;27268 P001.0382;24963 P001.0407;25041 P001.0437;27359 P001.0408;27387 P001.0438;27985 P001.0409;28052 P001.0388;29523 P001.0410;29614 P001.0390;28811 P001.0411;28889 P001.0392;29531 P001.0412;29622 P001.0394;30099 P001.0413;30190 P001.0396;30257 P001.0414;30293 P001.0398"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05773 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (54741) 2097152, degreeTerms% "05773 1;05777 -1;16996 -1;17222 -1;18695 -1;18815 -1;22295 -1;22458 -1;23038 -1;23144 -1;19174 -1;19320 -1;23044 -1;23148 -1;26350 -1;26408 -1;27217 -1;27268 -1;24968 -1;25044 -1;27359 -1;27387 -1;28804 -1;28882 -1;29523 -1;29614 -1;28006 -1;28059 -1;29531 -1;29622 -1;30107 -1;30198 -1;30257 -1;30293 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05777 P000.0049;16996 P001.0415;17222 P001.0369;18695 P001.0400;18815 P001.0370;22295 P001.0416;22458 P001.0373;23038 P001.0402;23144 P001.0374;19174 P001.0417;19320 P001.0377;23044 P001.0404;23148 P001.0378;26350 P001.0418;26408 P001.0431;27217 P001.0406;27268 P001.0382;24968 P001.0419;25044 P001.0385;27359 P001.0408;27387 P001.0438;28804 P001.0420;28882 P001.0389;29523 P001.0410;29614 P001.0390;28006 P001.0421;28059 P001.0393;29531 P001.0412;29622 P001.0394;30107 P001.0422;30198 P001.0397;30257 P001.0414;30293 P001.0398"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows06192
end
