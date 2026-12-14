module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P001
public import EN.Certificate.ReplayDegreeDirect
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
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayIndexedTargets
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02815 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1167345) 67108864, degreeTerms% "02815 1;02817 -1;06436 -1;07878 -1;10225 -1;10737 -1;12599 -1;13150 -1;13634 -2;14063 -2;10451 -1;11274 -1;14701 -1;14905 -1;15137 -1;15299 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02817 P000.0080;06436 P000.0065;07878 P000.0050;10225 P000.0066;10737 P000.0052;10451 P000.0067;11274 P000.0054;13634 P000.0068;14063 P000.0056;12599 P000.0069;13150 P000.0058;13634 P000.0070;14063 P000.0060;14701 P000.0071;14905 P000.0062;15137 P000.0072;15299 P000.0064"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02815 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-472391) 67108864, degreeTerms% "02815 1;02816 -1;08815 -1;10069 -1;10451 -1;11274 -1;12599 -1;13150 -1;13634 -1;14063 -1;13609 -1;14614 -1;14701 -2;14905 -2;15137 -1;15299 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02816 P000.0080;08815 P000.0077;10069 P000.0053;10451 P000.0067;11274 P000.0054;12599 P000.0074;13150 P000.0055;13634 P000.0068;14063 P000.0056;13609 P000.0078;14614 P000.0081;14701 P000.0071;14905 P000.0062;14701 P000.0076;14905 P000.0082;15137 P000.0072;15299 P000.0064"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02815 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-472391) 67108864, degreeTerms% "02815 1;02816 -1;08815 -1;10069 -1;12599 -1;13150 -1;10451 -1;11274 -1;13634 -1;14063 -1;13609 -1;14614 -1;14701 -2;14905 -2;15137 -1;15299 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02816 P000.0080;08815 P000.0077;10069 P000.0053;10451 P000.0067;11274 P000.0054;12599 P000.0074;13150 P000.0055;13634 P000.0068;14063 P000.0056;13609 P000.0078;14614 P000.0081;14701 P000.0071;14905 P000.0062;14701 P000.0076;14905 P000.0082;15137 P000.0072;15299 P000.0064"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05693 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-635743) 67108864, degreeTerms% "05693 1;05697 -1;16377 -1;17198 -2;18792 -1;18345 -2;19295 -2;22436 -2;23119 -2;25728 -1;26385 -2;27248 -1;24600 -1;25018 -2;27375 -1;27693 -2;28034 -2;28854 -2;29583 -2;29867 -1;30159 -2;30273 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05697 P000.0049;16377 P001.0367;17198 P001.0368;17198 P001.0369;18792 P001.0370;18345 P001.0371;19295 P001.0372;22436 P001.0373;23119 P001.0374;18345 P001.0375;22436 P001.0376;19295 P001.0377;23119 P001.0378;25728 P001.0430;26385 P001.0380;26385 P001.0431;27248 P001.0382;24600 P001.0383;25018 P001.0384;25018 P001.0385;27375 P001.0386;27693 P001.0387;28034 P001.0388;28854 P001.0389;29583 P001.0390;27693 P001.0432;28854 P001.0392;28034 P001.0433;29583 P001.0394;29867 P001.0395;30159 P001.0396;30159 P001.0397;30273 P001.0398"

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

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05693 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (314777) 16777216, degreeTerms% "05693 1;05696 -1;16970 -1;17198 -1;18679 -1;18792 -1;19145 -1;19295 -1;23011 -2;23119 -2;22272 -1;22436 -1;26318 -1;26385 -1;27197 -1;27248 -1;24932 -1;25018 -1;27337 -1;27375 -1;27967 -1;28034 -1;29492 -2;29583 -2;28776 -1;28854 -1;30068 -1;30159 -1;30237 -1;30273 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05696 P001.0434;16970 P001.0399;17198 P001.0368;18679 P001.0400;18792 P001.0370;19145 P001.0401;19295 P001.0372;23011 P001.0402;23119 P001.0374;22272 P001.0403;22436 P001.0376;23011 P001.0404;23119 P001.0378;26318 P001.0405;26385 P001.0380;27197 P001.0406;27248 P001.0382;24932 P001.0407;25018 P001.0384;27337 P001.0408;27375 P001.0386;27967 P001.0409;28034 P001.0388;29492 P001.0410;29583 P001.0390;28776 P001.0411;28854 P001.0392;29492 P001.0412;29583 P001.0394;30068 P001.0413;30159 P001.0396;30237 P001.0414;30273 P001.0398"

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

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05693 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (314777) 16777216, degreeTerms% "05693 1;05696 -1;16970 -1;17198 -1;18679 -1;18792 -1;22272 -1;22436 -1;23011 -2;23119 -2;19145 -1;19295 -1;26318 -1;26385 -1;27197 -1;27248 -1;24932 -1;25018 -1;27337 -1;27375 -1;28776 -1;28854 -1;29492 -2;29583 -2;27967 -1;28034 -1;30068 -1;30159 -1;30237 -1;30273 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05696 P001.0434;16970 P001.0399;17198 P001.0368;18679 P001.0400;18792 P001.0370;19145 P001.0401;19295 P001.0372;23011 P001.0402;23119 P001.0374;22272 P001.0403;22436 P001.0376;23011 P001.0404;23119 P001.0378;26318 P001.0405;26385 P001.0380;27197 P001.0406;27248 P001.0382;24932 P001.0407;25018 P001.0384;27337 P001.0408;27375 P001.0386;27967 P001.0409;28034 P001.0388;29492 P001.0410;29583 P001.0390;28776 P001.0411;28854 P001.0392;29492 P001.0412;29583 P001.0394;30068 P001.0413;30159 P001.0396;30237 P001.0414;30273 P001.0398"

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

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05693 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-25461) 33554432, degreeTerms% "05693 1;05695 -1;18165 -1;18345 -1;19145 -1;19295 -1;22272 -1;22436 -1;23011 -1;23119 -1;25706 -1;25728 -1;26318 -2;26385 -2;27197 -1;27248 -1;27637 -1;27693 -1;27967 -1;28034 -1;28776 -1;28854 -1;29492 -1;29583 -1;29821 -1;29867 -1;30068 -2;30159 -2;30237 -1;30273 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05695 P001.0434;18165 P001.0423;18345 P001.0371;19145 P001.0401;19295 P001.0372;22272 P001.0416;22436 P001.0373;23011 P001.0402;23119 P001.0374;25706 P001.0424;25728 P001.0430;26318 P001.0405;26385 P001.0380;26318 P001.0418;26385 P001.0431;27197 P001.0406;27248 P001.0382;27637 P001.0425;27693 P001.0387;27967 P001.0409;28034 P001.0388;28776 P001.0420;28854 P001.0389;29492 P001.0410;29583 P001.0390;29821 P001.0426;29867 P001.0395;30068 P001.0413;30159 P001.0396;30068 P001.0422;30159 P001.0397;30237 P001.0414;30273 P001.0398"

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

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05693 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-25461) 33554432, degreeTerms% "05693 1;05695 -1;18165 -1;18345 -1;22272 -1;22436 -1;19145 -1;19295 -1;23011 -1;23119 -1;25706 -1;25728 -1;26318 -2;26385 -2;27197 -1;27248 -1;27637 -1;27693 -1;28776 -1;28854 -1;27967 -1;28034 -1;29492 -1;29583 -1;29821 -1;29867 -1;30068 -2;30159 -2;30237 -1;30273 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05695 P001.0434;18165 P001.0423;18345 P001.0371;19145 P001.0401;19295 P001.0372;22272 P001.0416;22436 P001.0373;23011 P001.0402;23119 P001.0374;25706 P001.0424;25728 P001.0430;26318 P001.0405;26385 P001.0380;26318 P001.0418;26385 P001.0431;27197 P001.0406;27248 P001.0382;27637 P001.0425;27693 P001.0387;27967 P001.0409;28034 P001.0388;28776 P001.0420;28854 P001.0389;29492 P001.0410;29583 P001.0390;29821 P001.0426;29867 P001.0395;30068 P001.0413;30159 P001.0396;30068 P001.0422;30159 P001.0397;30237 P001.0414;30273 P001.0398"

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

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05693 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (56767) 16777216, degreeTerms% "05693 1;05694 -1;24517 -1;24600 -1;24932 -2;25018 -2;27337 -1;27375 -1;27637 -2;27693 -2;27967 -2;28034 -2;28776 -2;28854 -2;29492 -2;29583 -2;29821 -1;29867 -1;30068 -2;30159 -2;30237 -1;30273 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05694 P000.0049;24517 P001.0429;24600 P001.0383;24932 P001.0407;25018 P001.0384;24932 P001.0419;25018 P001.0385;27337 P001.0408;27375 P001.0386;27637 P001.0425;27693 P001.0387;27967 P001.0409;28034 P001.0388;28776 P001.0420;28854 P001.0389;29492 P001.0410;29583 P001.0390;27637 P001.0428;27693 P001.0432;28776 P001.0411;28854 P001.0392;27967 P001.0421;28034 P001.0433;29492 P001.0412;29583 P001.0394;29821 P001.0426;29867 P001.0395;30068 P001.0413;30159 P001.0396;30068 P001.0422;30159 P001.0397;30237 P001.0414;30273 P001.0398"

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

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02834 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1425247) 67108864, degreeTerms% "02834 1;02839 -1;05704 -1;07884 -1;07929 -1;10751 -1;10062 -1;11267 -1;13157 -1;14069 -1;10123 -1;13207 -1;11359 -1;14128 -1;14609 -1;14898 -1;14973 -1;15306 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02839 P000.0048;05704 P000.0049;07884 P000.0050;07929 P000.0051;10751 P000.0052;10062 P000.0053;11267 P000.0054;13157 P000.0055;14069 P000.0056;10123 P000.0083;13207 P000.0058;11359 P000.0059;14128 P000.0060;14609 P000.0084;14898 P000.0062;14973 P000.0063;15306 P000.0064"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02834 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1126167) 67108864, degreeTerms% "02834 1;02838 -1;06443 -1;07884 -1;10232 -1;10751 -1;10444 -1;11267 -1;13641 -1;14069 -1;12663 -1;13207 -1;13681 -1;14128 -1;14694 -1;14898 -1;15144 -1;15306 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02838 P000.0048;06443 P000.0065;07884 P000.0050;10232 P000.0066;10751 P000.0052;10444 P000.0067;11267 P000.0054;13641 P000.0068;14069 P000.0056;12663 P000.0069;13207 P000.0058;13681 P000.0070;14128 P000.0060;14694 P000.0071;14898 P000.0062;15144 P000.0072;15306 P000.0064"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02834 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-969621) 67108864, degreeTerms% "02834 1;02837 -1;06604 -1;07929 -1;10232 -1;10751 -1;12606 -1;13157 -1;13641 -1;14069 -1;10668 -1;11359 -1;13681 -1;14128 -1;14793 -1;14973 -1;15144 -1;15306 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02837 P000.0048;06604 P000.0073;07929 P000.0051;10232 P000.0066;10751 P000.0052;12606 P000.0074;13157 P000.0055;13641 P000.0068;14069 P000.0056;10668 P000.0075;11359 P000.0059;13681 P000.0070;14128 P000.0060;14793 P000.0076;14973 P000.0063;15144 P000.0072;15306 P000.0064"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02834 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-292395) 67108864, degreeTerms% "02834 1;02836 -1;08682 -1;10062 -1;10444 -1;11267 -1;12606 -1;13157 -1;13641 -1;14069 -1;13502 -1;14609 -1;14694 -1;14898 -1;14793 -1;14973 -1;15144 -1;15306 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02836 P000.0048;08682 P000.0077;10062 P000.0053;10444 P000.0067;11267 P000.0054;12606 P000.0074;13157 P000.0055;13641 P000.0068;14069 P000.0056;13502 P000.0078;14609 P000.0084;14694 P000.0071;14898 P000.0062;14793 P000.0076;14973 P000.0063;15144 P000.0072;15306 P000.0064"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02834 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-542699) 67108864, degreeTerms% "02834 1;02835 -1;08850 -1;10123 -1;12663 -1;13207 -1;10668 -1;11359 -1;13681 -1;14128 -1;13502 -1;14609 -1;14694 -1;14898 -1;14793 -1;14973 -1;15144 -1;15306 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02835 P000.0048;08850 P000.0079;10123 P000.0083;12663 P000.0069;13207 P000.0058;10668 P000.0075;11359 P000.0059;13681 P000.0070;14128 P000.0060;13502 P000.0078;14609 P000.0084;14694 P000.0071;14898 P000.0062;14793 P000.0076;14973 P000.0063;15144 P000.0072;15306 P000.0064"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05698 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-648025) 33554432, degreeTerms% "05698 1;05704 -1;16378 -1;17199 -1;17207 -1;18794 -1;18344 -1;19294 -1;22437 -1;23120 -1;18354 -1;22446 -1;19310 -1;23130 -1;25727 -1;26384 -1;26396 -1;27249 -1;24602 -1;25019 -1;25028 -1;27376 -1;27692 -1;28033 -1;28855 -1;29584 -1;27703 -1;28866 -1;28045 -1;29596 -1;29868 -1;30160 -1;30172 -1;30274 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05704 P000.0049;16378 P001.0367;17199 P001.0368;17207 P001.0369;18794 P001.0370;18344 P001.0371;19294 P001.0372;22437 P001.0373;23120 P001.0374;18354 P001.0435;22446 P001.0376;19310 P001.0377;23130 P001.0378;25727 P001.0436;26384 P001.0380;26396 P001.0381;27249 P001.0382;24602 P001.0383;25019 P001.0437;25028 P001.0385;27376 P001.0438;27692 P001.0387;28033 P001.0388;28855 P001.0389;29584 P001.0390;27703 P001.0391;28866 P001.0392;28045 P001.0393;29596 P001.0394;29868 P001.0395;30160 P001.0396;30172 P001.0397;30274 P001.0398"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05698 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-309805) 33554432, degreeTerms% "05698 1;05703 -1;16971 -1;17199 -1;18680 -1;18794 -1;19144 -1;19294 -1;23012 -1;23120 -1;22283 -1;22446 -1;23023 -1;23130 -1;26317 -1;26384 -1;27198 -1;27249 -1;24934 -1;25019 -1;27339 -1;27376 -1;27966 -1;28033 -1;29493 -1;29584 -1;28788 -1;28866 -1;29505 -1;29596 -1;30069 -1;30160 -1;30238 -1;30274 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05703 P000.0049;16971 P001.0399;17199 P001.0368;18680 P001.0400;18794 P001.0370;19144 P001.0401;19294 P001.0372;23012 P001.0402;23120 P001.0374;22283 P001.0403;22446 P001.0376;23023 P001.0404;23130 P001.0378;26317 P001.0405;26384 P001.0380;27198 P001.0406;27249 P001.0382;24934 P001.0407;25019 P001.0437;27339 P001.0408;27376 P001.0438;27966 P001.0409;28033 P001.0388;29493 P001.0410;29584 P001.0390;28788 P001.0411;28866 P001.0392;29505 P001.0412;29596 P001.0394;30069 P001.0413;30160 P001.0396;30238 P001.0414;30274 P001.0398"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06096

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05698 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (265757) 16777216, degreeTerms% "05698 1;05702 -1;16980 -1;17207 -1;18680 -1;18794 -1;22273 -1;22437 -1;23012 -1;23120 -1;19163 -1;19310 -1;23023 -1;23130 -1;26338 -1;26396 -1;27198 -1;27249 -1;24944 -1;25028 -1;27339 -1;27376 -1;28777 -1;28855 -1;29493 -1;29584 -1;27988 -1;28045 -1;29505 -1;29596 -1;30081 -1;30172 -1;30238 -1;30274 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05702 P000.0049;16980 P001.0415;17207 P001.0369;18680 P001.0400;18794 P001.0370;22273 P001.0416;22437 P001.0373;23012 P001.0402;23120 P001.0374;19163 P001.0417;19310 P001.0377;23023 P001.0404;23130 P001.0378;26338 P001.0418;26396 P001.0381;27198 P001.0406;27249 P001.0382;24944 P001.0419;25028 P001.0385;27339 P001.0408;27376 P001.0438;28777 P001.0420;28855 P001.0389;29493 P001.0410;29584 P001.0390;27988 P001.0421;28045 P001.0393;29505 P001.0412;29596 P001.0394;30081 P001.0422;30172 P001.0397;30238 P001.0414;30274 P001.0398"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05698 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-147445) 8388608, degreeTerms% "05698 1;05701 -1;18156 -1;18344 -1;19144 -1;19294 -1;22273 -1;22437 -1;23012 -1;23120 -1;25697 -1;25727 -1;26317 -1;26384 -1;26338 -1;26396 -1;27198 -1;27249 -1;27636 -1;27692 -1;27966 -1;28033 -1;28777 -1;28855 -1;29493 -1;29584 -1;29822 -1;29868 -1;30069 -1;30160 -1;30081 -1;30172 -1;30238 -1;30274 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05701 P000.0049;18156 P001.0423;18344 P001.0371;19144 P001.0401;19294 P001.0372;22273 P001.0416;22437 P001.0373;23012 P001.0402;23120 P001.0374;25697 P001.0424;25727 P001.0436;26317 P001.0405;26384 P001.0380;26338 P001.0418;26396 P001.0381;27198 P001.0406;27249 P001.0382;27636 P001.0425;27692 P001.0387;27966 P001.0409;28033 P001.0388;28777 P001.0420;28855 P001.0389;29493 P001.0410;29584 P001.0390;29822 P001.0426;29868 P001.0395;30069 P001.0413;30160 P001.0396;30081 P001.0422;30172 P001.0397;30238 P001.0414;30274 P001.0398"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05698 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-548121) 67108864, degreeTerms% "05698 1;05700 -1;18173 -1;18354 -1;22283 -1;22446 -1;19163 -1;19310 -1;23023 -1;23130 -1;25697 -1;25727 -1;26317 -1;26384 -1;26338 -1;26396 -1;27198 -1;27249 -1;27656 -1;27703 -1;28788 -1;28866 -1;27988 -1;28045 -1;29505 -1;29596 -1;29822 -1;29868 -1;30069 -1;30160 -1;30081 -1;30172 -1;30238 -1;30274 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05700 P000.0049;18173 P001.0427;18354 P001.0435;22283 P001.0403;22446 P001.0376;19163 P001.0417;19310 P001.0377;23023 P001.0404;23130 P001.0378;25697 P001.0424;25727 P001.0436;26317 P001.0405;26384 P001.0380;26338 P001.0418;26396 P001.0381;27198 P001.0406;27249 P001.0382;27656 P001.0428;27703 P001.0391;28788 P001.0411;28866 P001.0392;27988 P001.0421;28045 P001.0393;29505 P001.0412;29596 P001.0394;29822 P001.0426;29868 P001.0395;30069 P001.0413;30160 P001.0396;30081 P001.0422;30172 P001.0397;30238 P001.0414;30274 P001.0398"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05698 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (76979) 33554432, degreeTerms% "05698 1;05699 -1;24519 -1;24602 -1;24934 -1;25019 -1;24944 -1;25028 -1;27339 -1;27376 -1;27636 -1;27692 -1;27966 -1;28033 -1;28777 -1;28855 -1;29493 -1;29584 -1;27656 -1;27703 -1;28788 -1;28866 -1;27988 -1;28045 -1;29505 -1;29596 -1;29822 -1;29868 -1;30069 -1;30160 -1;30081 -1;30172 -1;30238 -1;30274 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05699 P000.0049;24519 P001.0429;24602 P001.0383;24934 P001.0407;25019 P001.0437;24944 P001.0419;25028 P001.0385;27339 P001.0408;27376 P001.0438;27636 P001.0425;27692 P001.0387;27966 P001.0409;28033 P001.0388;28777 P001.0420;28855 P001.0389;29493 P001.0410;29584 P001.0390;27656 P001.0428;27703 P001.0391;28788 P001.0411;28866 P001.0392;27988 P001.0421;28045 P001.0393;29505 P001.0412;29596 P001.0394;29822 P001.0426;29868 P001.0395;30069 P001.0413;30160 P001.0396;30081 P001.0422;30172 P001.0397;30238 P001.0414;30274 P001.0398"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02855 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1006261) 67108864, degreeTerms% "02855 1;02860 -1;05711 -1;07891 -1;07922 -1;10758 -1;10083 -1;11280 -1;13163 -1;14075 -1;10069 -1;13201 -1;11313 -1;14121 -1;14614 -1;14912 -1;14966 -1;15313 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02860 P000.0048;05711 P000.0049;07891 P000.0050;07922 P000.0051;10758 P000.0052;10083 P000.0053;11280 P000.0054;13163 P000.0055;14075 P000.0056;10069 P000.0083;13201 P000.0058;11313 P000.0059;14121 P000.0060;14614 P000.0085;14912 P000.0062;14966 P000.0082;15313 P000.0064"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02855 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (60053) 67108864, degreeTerms% "02855 1;02859 -1;06450 -1;07891 -1;10239 -1;10758 -1;10458 -1;11280 -1;13648 -1;14075 -1;12656 -1;13201 -1;13674 -1;14121 -1;14708 -1;14912 -1;15151 -1;15313 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02859 P000.0048;06450 P000.0065;07891 P000.0050;10239 P000.0066;10758 P000.0052;10458 P000.0067;11280 P000.0054;13648 P000.0068;14075 P000.0056;12656 P000.0069;13201 P000.0058;13674 P000.0070;14121 P000.0060;14708 P000.0071;14912 P000.0062;15151 P000.0072;15313 P000.0064"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02855 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-590525) 67108864, degreeTerms% "02855 1;02858 -1;06597 -1;07922 -1;10239 -1;10758 -1;12613 -1;13163 -1;13648 -1;14075 -1;10633 -1;11313 -1;13674 -1;14121 -1;14733 -1;14966 -1;15151 -1;15313 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02858 P000.0048;06597 P000.0073;07922 P000.0051;10239 P000.0066;10758 P000.0052;12613 P000.0074;13163 P000.0055;13648 P000.0068;14075 P000.0056;10633 P000.0075;11313 P000.0059;13674 P000.0070;14121 P000.0060;14733 P000.0076;14966 P000.0082;15151 P000.0072;15313 P000.0064"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02855 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-281439) 33554432, degreeTerms% "02855 1;02857 -1;08822 -1;10083 -1;10458 -1;11280 -1;12613 -1;13163 -1;13648 -1;14075 -1;13509 -1;14614 -1;14708 -1;14912 -1;14733 -1;14966 -1;15151 -1;15313 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02857 P000.0048;08822 P000.0077;10083 P000.0053;10458 P000.0067;11280 P000.0054;12613 P000.0074;13163 P000.0055;13648 P000.0068;14075 P000.0056;13509 P000.0086;14614 P000.0085;14708 P000.0071;14912 P000.0062;14733 P000.0076;14966 P000.0082;15151 P000.0072;15313 P000.0064"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02855 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-132013) 67108864, degreeTerms% "02855 1;02856 -1;08689 -1;10069 -1;12656 -1;13201 -1;10633 -1;11313 -1;13674 -1;14121 -1;13509 -1;14614 -1;14708 -1;14912 -1;14733 -1;14966 -1;15151 -1;15313 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02856 P000.0048;08689 P000.0079;10069 P000.0083;12656 P000.0069;13201 P000.0058;10633 P000.0075;11313 P000.0059;13674 P000.0070;14121 P000.0060;13509 P000.0086;14614 P000.0085;14708 P000.0071;14912 P000.0062;14733 P000.0076;14966 P000.0082;15151 P000.0072;15313 P000.0064"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05705 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-821763) 67108864, degreeTerms% "05705 1;05711 -1;16379 -1;17200 -1;17206 -1;18795 -1;18347 -1;19296 -1;22438 -1;23121 -1;18345 -1;22445 -1;19302 -1;23129 -1;25728 -1;26386 -1;26395 -1;27250 -1;24603 -1;25020 -1;25027 -1;27377 -1;27695 -1;28036 -1;28856 -1;29585 -1;27702 -1;28865 -1;28044 -1;29595 -1;29869 -1;30161 -1;30171 -1;30275 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05711 P000.0049;16379 P001.0367;17200 P001.0368;17206 P001.0369;18795 P001.0370;18347 P001.0371;19296 P001.0372;22438 P001.0373;23121 P001.0374;18345 P001.0435;22445 P001.0376;19302 P001.0377;23129 P001.0378;25728 P001.0439;26386 P001.0380;26395 P001.0431;27250 P001.0382;24603 P001.0383;25020 P001.0384;25027 P001.0385;27377 P001.0386;27695 P001.0387;28036 P001.0388;28856 P001.0389;29585 P001.0390;27702 P001.0432;28865 P001.0392;28044 P001.0433;29595 P001.0394;29869 P001.0395;30161 P001.0396;30171 P001.0397;30275 P001.0398"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05705 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (431965) 67108864, degreeTerms% "05705 1;05710 -1;16972 -1;17200 -1;18681 -1;18795 -1;19146 -1;19296 -1;23013 -1;23121 -1;22282 -1;22445 -1;23022 -1;23129 -1;26319 -1;26386 -1;27199 -1;27250 -1;24935 -1;25020 -1;27340 -1;27377 -1;27969 -1;28036 -1;29494 -1;29585 -1;28787 -1;28865 -1;29504 -1;29595 -1;30070 -1;30161 -1;30239 -1;30275 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05710 P000.0049;16972 P001.0399;17200 P001.0368;18681 P001.0400;18795 P001.0370;19146 P001.0401;19296 P001.0372;23013 P001.0402;23121 P001.0374;22282 P001.0403;22445 P001.0376;23022 P001.0404;23129 P001.0378;26319 P001.0405;26386 P001.0380;27199 P001.0406;27250 P001.0382;24935 P001.0407;25020 P001.0384;27340 P001.0408;27377 P001.0386;27969 P001.0409;28036 P001.0388;29494 P001.0410;29585 P001.0390;28787 P001.0411;28865 P001.0392;29504 P001.0412;29595 P001.0394;30070 P001.0413;30161 P001.0396;30239 P001.0414;30275 P001.0398"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05705 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-190777) 33554432, degreeTerms% "05705 1;05709 -1;16979 -1;17206 -1;18681 -1;18795 -1;22274 -1;22438 -1;23013 -1;23121 -1;19154 -1;19302 -1;23022 -1;23129 -1;26328 -1;26395 -1;27199 -1;27250 -1;24943 -1;25027 -1;27340 -1;27377 -1;28778 -1;28856 -1;29494 -1;29585 -1;27977 -1;28044 -1;29504 -1;29595 -1;30080 -1;30171 -1;30239 -1;30275 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05709 P000.0049;16979 P001.0415;17206 P001.0369;18681 P001.0400;18795 P001.0370;22274 P001.0416;22438 P001.0373;23013 P001.0402;23121 P001.0374;19154 P001.0417;19302 P001.0377;23022 P001.0404;23129 P001.0378;26328 P001.0418;26395 P001.0431;27199 P001.0406;27250 P001.0382;24943 P001.0419;25027 P001.0385;27340 P001.0408;27377 P001.0386;28778 P001.0420;28856 P001.0389;29494 P001.0410;29585 P001.0390;27977 P001.0421;28044 P001.0433;29504 P001.0412;29595 P001.0394;30080 P001.0422;30171 P001.0397;30239 P001.0414;30275 P001.0398"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05705 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (224185) 67108864, degreeTerms% "05705 1;05708 -1;18166 -1;18347 -1;19146 -1;19296 -1;22274 -1;22438 -1;23013 -1;23121 -1;25698 -1;25728 -1;26319 -1;26386 -1;26328 -1;26395 -1;27199 -1;27250 -1;27639 -1;27695 -1;27969 -1;28036 -1;28778 -1;28856 -1;29494 -1;29585 -1;29823 -1;29869 -1;30070 -1;30161 -1;30080 -1;30171 -1;30239 -1;30275 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05708 P000.0049;18166 P001.0423;18347 P001.0371;19146 P001.0401;19296 P001.0372;22274 P001.0416;22438 P001.0373;23013 P001.0402;23121 P001.0374;25698 P001.0440;25728 P001.0439;26319 P001.0405;26386 P001.0380;26328 P001.0418;26395 P001.0431;27199 P001.0406;27250 P001.0382;27639 P001.0425;27695 P001.0387;27969 P001.0409;28036 P001.0388;28778 P001.0420;28856 P001.0389;29494 P001.0410;29585 P001.0390;29823 P001.0426;29869 P001.0395;30070 P001.0413;30161 P001.0396;30080 P001.0422;30171 P001.0397;30239 P001.0414;30275 P001.0398"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05705 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (98963) 16777216, degreeTerms% "05705 1;05707 -1;18157 -1;18345 -1;22282 -1;22445 -1;19154 -1;19302 -1;23022 -1;23129 -1;25698 -1;25728 -1;26319 -1;26386 -1;26328 -1;26395 -1;27199 -1;27250 -1;27646 -1;27702 -1;28787 -1;28865 -1;27977 -1;28044 -1;29504 -1;29595 -1;29823 -1;29869 -1;30070 -1;30161 -1;30080 -1;30171 -1;30239 -1;30275 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05707 P000.0049;18157 P001.0427;18345 P001.0435;22282 P001.0403;22445 P001.0376;19154 P001.0417;19302 P001.0377;23022 P001.0404;23129 P001.0378;25698 P001.0440;25728 P001.0439;26319 P001.0405;26386 P001.0380;26328 P001.0418;26395 P001.0431;27199 P001.0406;27250 P001.0382;27646 P001.0428;27702 P001.0432;28787 P001.0411;28865 P001.0392;27977 P001.0421;28044 P001.0433;29504 P001.0412;29595 P001.0394;29823 P001.0426;29869 P001.0395;30070 P001.0413;30161 P001.0396;30080 P001.0422;30171 P001.0397;30239 P001.0414;30275 P001.0398"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05705 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1130547) 67108864, degreeTerms% "05705 1;05706 -1;24520 -1;24603 -1;24935 -1;25020 -1;24943 -1;25027 -1;27340 -1;27377 -1;27639 -1;27695 -1;27969 -1;28036 -1;28778 -1;28856 -1;29494 -1;29585 -1;27646 -1;27702 -1;28787 -1;28865 -1;27977 -1;28044 -1;29504 -1;29595 -1;29823 -1;29869 -1;30070 -1;30161 -1;30080 -1;30171 -1;30239 -1;30275 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05706 P000.0049;24520 P001.0429;24603 P001.0383;24935 P001.0407;25020 P001.0384;24943 P001.0419;25027 P001.0385;27340 P001.0408;27377 P001.0386;27639 P001.0425;27695 P001.0387;27969 P001.0409;28036 P001.0388;28778 P001.0420;28856 P001.0389;29494 P001.0410;29585 P001.0390;27646 P001.0428;27702 P001.0432;28787 P001.0411;28865 P001.0392;27977 P001.0421;28044 P001.0433;29504 P001.0412;29595 P001.0394;29823 P001.0426;29869 P001.0395;30070 P001.0413;30161 P001.0396;30080 P001.0422;30171 P001.0397;30239 P001.0414;30275 P001.0398"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05712 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-709355) 67108864, degreeTerms% "05712 1;05718 -1;16380 -1;17201 -1;17208 -1;18796 -1;18348 -1;19297 -1;22439 -1;23122 -1;18355 -1;22447 -1;19311 -1;23131 -1;25729 -1;26387 -1;26397 -1;27251 -1;24601 -1;25019 -1;25026 -1;27376 -1;27694 -1;28035 -1;28857 -1;29586 -1;27704 -1;28867 -1;28046 -1;29597 -1;29870 -1;30162 -1;30173 -1;30276 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05718 P000.0049;16380 P001.0367;17201 P001.0368;17208 P001.0369;18796 P001.0370;18348 P001.0371;19297 P001.0372;22439 P001.0373;23122 P001.0374;18355 P001.0375;22447 P001.0376;19311 P001.0377;23131 P001.0378;25729 P001.0379;26387 P001.0380;26397 P001.0381;27251 P001.0382;24601 P001.0383;25019 P001.0384;25026 P001.0385;27376 P001.0386;27694 P001.0387;28035 P001.0388;28857 P001.0389;29586 P001.0390;27704 P001.0391;28867 P001.0392;28046 P001.0393;29597 P001.0394;29870 P001.0395;30162 P001.0396;30173 P001.0397;30276 P001.0398"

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

end EN.Certificate.ReplayDegreeRows.Rows06096
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06112

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05712 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (8215) 4194304, degreeTerms% "05712 1;05717 -1;16973 -1;17201 -1;18682 -1;18796 -1;19147 -1;19297 -1;23014 -1;23122 -1;22284 -1;22447 -1;23024 -1;23131 -1;26320 -1;26387 -1;27200 -1;27251 -1;24933 -1;25019 -1;27338 -1;27376 -1;27968 -1;28035 -1;29495 -1;29586 -1;28789 -1;28867 -1;29506 -1;29597 -1;30071 -1;30162 -1;30240 -1;30276 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05717 P000.0049;16973 P001.0399;17201 P001.0368;18682 P001.0400;18796 P001.0370;19147 P001.0401;19297 P001.0372;23014 P001.0402;23122 P001.0374;22284 P001.0403;22447 P001.0376;23024 P001.0404;23131 P001.0378;26320 P001.0405;26387 P001.0380;27200 P001.0406;27251 P001.0382;24933 P001.0407;25019 P001.0384;27338 P001.0408;27376 P001.0386;27968 P001.0409;28035 P001.0388;29495 P001.0410;29586 P001.0390;28789 P001.0411;28867 P001.0392;29506 P001.0412;29597 P001.0394;30071 P001.0413;30162 P001.0396;30240 P001.0414;30276 P001.0398"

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

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05712 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (183227) 67108864, degreeTerms% "05712 1;05716 -1;16981 -1;17208 -1;18682 -1;18796 -1;22275 -1;22439 -1;23014 -1;23122 -1;19164 -1;19311 -1;23024 -1;23131 -1;26339 -1;26397 -1;27200 -1;27251 -1;24942 -1;25026 -1;27338 -1;27376 -1;28779 -1;28857 -1;29495 -1;29586 -1;27987 -1;28046 -1;29506 -1;29597 -1;30082 -1;30173 -1;30240 -1;30276 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05716 P000.0049;16981 P001.0415;17208 P001.0369;18682 P001.0400;18796 P001.0370;22275 P001.0416;22439 P001.0373;23014 P001.0402;23122 P001.0374;19164 P001.0417;19311 P001.0377;23024 P001.0404;23131 P001.0378;26339 P001.0418;26397 P001.0381;27200 P001.0406;27251 P001.0382;24942 P001.0419;25026 P001.0385;27338 P001.0408;27376 P001.0386;28779 P001.0420;28857 P001.0389;29495 P001.0410;29586 P001.0390;27987 P001.0421;28046 P001.0393;29506 P001.0412;29597 P001.0394;30082 P001.0422;30173 P001.0397;30240 P001.0414;30276 P001.0398"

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

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05712 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-376795) 67108864, degreeTerms% "05712 1;05715 -1;18167 -1;18348 -1;19147 -1;19297 -1;22275 -1;22439 -1;23014 -1;23122 -1;25707 -1;25729 -1;26320 -1;26387 -1;26339 -1;26397 -1;27200 -1;27251 -1;27638 -1;27694 -1;27968 -1;28035 -1;28779 -1;28857 -1;29495 -1;29586 -1;29824 -1;29870 -1;30071 -1;30162 -1;30082 -1;30173 -1;30240 -1;30276 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05715 P000.0049;18167 P001.0423;18348 P001.0371;19147 P001.0401;19297 P001.0372;22275 P001.0416;22439 P001.0373;23014 P001.0402;23122 P001.0374;25707 P001.0424;25729 P001.0379;26320 P001.0405;26387 P001.0380;26339 P001.0418;26397 P001.0381;27200 P001.0406;27251 P001.0382;27638 P001.0425;27694 P001.0387;27968 P001.0409;28035 P001.0388;28779 P001.0420;28857 P001.0389;29495 P001.0410;29586 P001.0390;29824 P001.0426;29870 P001.0395;30071 P001.0413;30162 P001.0396;30082 P001.0422;30173 P001.0397;30240 P001.0414;30276 P001.0398"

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

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05712 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-424977) 67108864, degreeTerms% "05712 1;05714 -1;18174 -1;18355 -1;22284 -1;22447 -1;19164 -1;19311 -1;23024 -1;23131 -1;25707 -1;25729 -1;26320 -1;26387 -1;26339 -1;26397 -1;27200 -1;27251 -1;27655 -1;27704 -1;28789 -1;28867 -1;27987 -1;28046 -1;29506 -1;29597 -1;29824 -1;29870 -1;30071 -1;30162 -1;30082 -1;30173 -1;30240 -1;30276 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05714 P000.0049;18174 P001.0427;18355 P001.0375;22284 P001.0403;22447 P001.0376;19164 P001.0417;19311 P001.0377;23024 P001.0404;23131 P001.0378;25707 P001.0424;25729 P001.0379;26320 P001.0405;26387 P001.0380;26339 P001.0418;26397 P001.0381;27200 P001.0406;27251 P001.0382;27655 P001.0428;27704 P001.0391;28789 P001.0411;28867 P001.0392;27987 P001.0421;28046 P001.0393;29506 P001.0412;29597 P001.0394;29824 P001.0426;29870 P001.0395;30071 P001.0413;30162 P001.0396;30082 P001.0422;30173 P001.0397;30240 P001.0414;30276 P001.0398"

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

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05712 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (118589) 67108864, degreeTerms% "05712 1;05713 -1;24518 -1;24601 -1;24933 -1;25019 -1;24942 -1;25026 -1;27338 -1;27376 -1;27638 -1;27694 -1;27968 -1;28035 -1;28779 -1;28857 -1;29495 -1;29586 -1;27655 -1;27704 -1;28789 -1;28867 -1;27987 -1;28046 -1;29506 -1;29597 -1;29824 -1;29870 -1;30071 -1;30162 -1;30082 -1;30173 -1;30240 -1;30276 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05713 P000.0049;24518 P001.0429;24601 P001.0383;24933 P001.0407;25019 P001.0384;24942 P001.0419;25026 P001.0385;27338 P001.0408;27376 P001.0386;27638 P001.0425;27694 P001.0387;27968 P001.0409;28035 P001.0388;28779 P001.0420;28857 P001.0389;29495 P001.0410;29586 P001.0390;27655 P001.0428;27704 P001.0391;28789 P001.0411;28867 P001.0392;27987 P001.0421;28046 P001.0393;29506 P001.0412;29597 P001.0394;29824 P001.0426;29870 P001.0395;30071 P001.0413;30162 P001.0396;30082 P001.0422;30173 P001.0397;30240 P001.0414;30276 P001.0398"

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

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02876 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-438319) 67108864, degreeTerms% "02876 1;02881 -1;05725 -1;07897 -1;07935 -1;10765 -1;10090 -1;11287 -1;13169 -1;14082 -1;10130 -1;13213 -1;11366 -1;14135 -1;14621 -1;14926 -1;15001 -1;15344 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02881 P000.0048;05725 P000.0049;07897 P000.0050;07935 P000.0051;10765 P000.0052;10090 P000.0053;11287 P000.0054;13169 P000.0055;14082 P000.0056;10130 P000.0057;13213 P000.0058;11366 P000.0059;14135 P000.0060;14621 P000.0081;14926 P000.0062;15001 P000.0063;15344 P000.0064"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02876 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (522993) 67108864, degreeTerms% "02876 1;02880 -1;06415 -1;07897 -1;10224 -1;10765 -1;10423 -1;11287 -1;13633 -1;14082 -1;12654 -1;13213 -1;13686 -1;14135 -1;14707 -1;14926 -1;15182 -1;15344 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02880 P000.0048;06415 P000.0065;07897 P000.0050;10224 P000.0093;10765 P000.0052;10423 P000.0067;11287 P000.0054;13633 P000.0088;14082 P000.0056;12654 P000.0089;13213 P000.0058;13686 P000.0094;14135 P000.0060;14707 P000.0090;14926 P000.0062;15182 P000.0072;15344 P000.0064"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02876 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (39293) 67108864, degreeTerms% "02876 1;02879 -1;06485 -1;07935 -1;10224 -1;10765 -1;12620 -1;13169 -1;13633 -1;14082 -1;10507 -1;11366 -1;13686 -1;14135 -1;14800 -1;15001 -1;15182 -1;15344 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02879 P000.0048;06485 P000.0073;07935 P000.0051;10224 P000.0093;10765 P000.0052;12620 P000.0074;13169 P000.0055;13633 P000.0088;14082 P000.0056;10507 P000.0075;11366 P000.0059;13686 P000.0094;14135 P000.0060;14800 P000.0076;15001 P000.0063;15182 P000.0072;15344 P000.0064"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02876 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (138321) 67108864, degreeTerms% "02876 1;02878 -1;08829 -1;10090 -1;10423 -1;11287 -1;12620 -1;13169 -1;13633 -1;14082 -1;13615 -1;14621 -1;14707 -1;14926 -1;14800 -1;15001 -1;15182 -1;15344 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02878 P000.0048;08829 P000.0077;10090 P000.0053;10423 P000.0067;11287 P000.0054;12620 P000.0074;13169 P000.0055;13633 P000.0088;14082 P000.0056;13615 P000.0078;14621 P000.0081;14707 P000.0090;14926 P000.0062;14800 P000.0076;15001 P000.0063;15182 P000.0072;15344 P000.0064"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02876 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (3281) 2097152, degreeTerms% "02876 1;02877 -1;08857 -1;10130 -1;12654 -1;13213 -1;10507 -1;11366 -1;13686 -1;14135 -1;13615 -1;14621 -1;14707 -1;14926 -1;14800 -1;15001 -1;15182 -1;15344 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02877 P000.0048;08857 P000.0079;10130 P000.0057;12654 P000.0089;13213 P000.0058;10507 P000.0075;11366 P000.0059;13686 P000.0094;14135 P000.0060;13615 P000.0078;14621 P000.0081;14707 P000.0090;14926 P000.0062;14800 P000.0076;15001 P000.0063;15182 P000.0072;15344 P000.0064"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05719 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (145685) 33554432, degreeTerms% "05719 1;05725 -1;16381 -1;17202 -1;17209 -1;18797 -1;18349 -1;19298 -1;22440 -1;23123 -1;18356 -1;22448 -1;19312 -1;23132 -1;25730 -1;26389 -1;26401 -1;27256 -1;24604 -1;25021 -1;25029 -1;27378 -1;27696 -1;28038 -1;28861 -1;29591 -1;27707 -1;28871 -1;28050 -1;29602 -1;29874 -1;30167 -1;30178 -1;30282 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05725 P000.0049;16381 P001.0367;17202 P001.0368;17209 P001.0369;18797 P001.0370;18349 P001.0371;19298 P001.0372;22440 P001.0373;23123 P001.0374;18356 P001.0375;22448 P001.0376;19312 P001.0377;23132 P001.0378;25730 P001.0430;26389 P001.0380;26401 P001.0381;27256 P001.0382;24604 P001.0383;25021 P001.0384;25029 P001.0385;27378 P001.0386;27696 P001.0387;28038 P001.0388;28861 P001.0389;29591 P001.0390;27707 P001.0391;28871 P001.0392;28050 P001.0393;29602 P001.0394;29874 P001.0395;30167 P001.0396;30178 P001.0397;30282 P001.0398"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05719 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-460149) 67108864, degreeTerms% "05719 1;05724 -1;16974 -1;17202 -1;18683 -1;18797 -1;19148 -1;19298 -1;23015 -1;23123 -1;22285 -1;22448 -1;23025 -1;23132 -1;26322 -1;26389 -1;27205 -1;27256 -1;24936 -1;25021 -1;27341 -1;27378 -1;27971 -1;28038 -1;29500 -1;29591 -1;28793 -1;28871 -1;29511 -1;29602 -1;30076 -1;30167 -1;30246 -1;30282 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05724 P000.0049;16974 P001.0399;17202 P001.0368;18683 P001.0400;18797 P001.0370;19148 P001.0401;19298 P001.0372;23015 P001.0402;23123 P001.0374;22285 P001.0403;22448 P001.0376;23025 P001.0404;23132 P001.0378;26322 P001.0405;26389 P001.0380;27205 P001.0406;27256 P001.0382;24936 P001.0407;25021 P001.0384;27341 P001.0408;27378 P001.0386;27971 P001.0409;28038 P001.0388;29500 P001.0410;29591 P001.0390;28793 P001.0411;28871 P001.0392;29511 P001.0412;29602 P001.0394;30076 P001.0413;30167 P001.0396;30246 P001.0414;30282 P001.0398"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05719 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (600947) 33554432, degreeTerms% "05719 1;05723 -1;16982 -1;17209 -1;18683 -1;18797 -1;22276 -1;22440 -1;23015 -1;23123 -1;19165 -1;19312 -1;23025 -1;23132 -1;26341 -1;26401 -1;27205 -1;27256 -1;24945 -1;25029 -1;27341 -1;27378 -1;28783 -1;28861 -1;29500 -1;29591 -1;27990 -1;28050 -1;29511 -1;29602 -1;30087 -1;30178 -1;30246 -1;30282 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05723 P000.0049;16982 P001.0415;17209 P001.0369;18683 P001.0400;18797 P001.0370;22276 P001.0416;22440 P001.0373;23015 P001.0402;23123 P001.0374;19165 P001.0417;19312 P001.0377;23025 P001.0404;23132 P001.0378;26341 P001.0418;26401 P001.0381;27205 P001.0406;27256 P001.0382;24945 P001.0419;25029 P001.0385;27341 P001.0408;27378 P001.0386;28783 P001.0420;28861 P001.0389;29500 P001.0410;29591 P001.0390;27990 P001.0421;28050 P001.0393;29511 P001.0412;29602 P001.0394;30087 P001.0422;30178 P001.0397;30246 P001.0414;30282 P001.0398"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05719 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-288001) 33554432, degreeTerms% "05719 1;05722 -1;18170 -1;18349 -1;19148 -1;19298 -1;22276 -1;22440 -1;23015 -1;23123 -1;25712 -1;25730 -1;26322 -1;26389 -1;26341 -1;26401 -1;27205 -1;27256 -1;27640 -1;27696 -1;27971 -1;28038 -1;28783 -1;28861 -1;29500 -1;29591 -1;29828 -1;29874 -1;30076 -1;30167 -1;30087 -1;30178 -1;30246 -1;30282 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05722 P000.0049;18170 P001.0423;18349 P001.0371;19148 P001.0401;19298 P001.0372;22276 P001.0416;22440 P001.0373;23015 P001.0402;23123 P001.0374;25712 P001.0424;25730 P001.0430;26322 P001.0405;26389 P001.0380;26341 P001.0418;26401 P001.0381;27205 P001.0406;27256 P001.0382;27640 P001.0425;27696 P001.0387;27971 P001.0409;28038 P001.0388;28783 P001.0420;28861 P001.0389;29500 P001.0410;29591 P001.0390;29828 P001.0426;29874 P001.0395;30076 P001.0413;30167 P001.0396;30087 P001.0422;30178 P001.0397;30246 P001.0414;30282 P001.0398"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05719 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (91425) 67108864, degreeTerms% "05719 1;05721 -1;18177 -1;18356 -1;22285 -1;22448 -1;19165 -1;19312 -1;23025 -1;23132 -1;25712 -1;25730 -1;26322 -1;26389 -1;26341 -1;26401 -1;27205 -1;27256 -1;27657 -1;27707 -1;28793 -1;28871 -1;27990 -1;28050 -1;29511 -1;29602 -1;29828 -1;29874 -1;30076 -1;30167 -1;30087 -1;30178 -1;30246 -1;30282 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05721 P000.0049;18177 P001.0427;18356 P001.0375;22285 P001.0403;22448 P001.0376;19165 P001.0417;19312 P001.0377;23025 P001.0404;23132 P001.0378;25712 P001.0424;25730 P001.0430;26322 P001.0405;26389 P001.0380;26341 P001.0418;26401 P001.0381;27205 P001.0406;27256 P001.0382;27657 P001.0428;27707 P001.0391;28793 P001.0411;28871 P001.0392;27990 P001.0421;28050 P001.0393;29511 P001.0412;29602 P001.0394;29828 P001.0426;29874 P001.0395;30076 P001.0413;30167 P001.0396;30087 P001.0422;30178 P001.0397;30246 P001.0414;30282 P001.0398"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05719 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1069561) 67108864, degreeTerms% "05719 1;05720 -1;24521 -1;24604 -1;24936 -1;25021 -1;24945 -1;25029 -1;27341 -1;27378 -1;27640 -1;27696 -1;27971 -1;28038 -1;28783 -1;28861 -1;29500 -1;29591 -1;27657 -1;27707 -1;28793 -1;28871 -1;27990 -1;28050 -1;29511 -1;29602 -1;29828 -1;29874 -1;30076 -1;30167 -1;30087 -1;30178 -1;30246 -1;30282 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05720 P000.0049;24521 P001.0429;24604 P001.0383;24936 P001.0407;25021 P001.0384;24945 P001.0419;25029 P001.0385;27341 P001.0408;27378 P001.0386;27640 P001.0425;27696 P001.0387;27971 P001.0409;28038 P001.0388;28783 P001.0420;28861 P001.0389;29500 P001.0410;29591 P001.0390;27657 P001.0428;27707 P001.0391;28793 P001.0411;28871 P001.0392;27990 P001.0421;28050 P001.0393;29511 P001.0412;29602 P001.0394;29828 P001.0426;29874 P001.0395;30076 P001.0413;30167 P001.0396;30087 P001.0422;30178 P001.0397;30246 P001.0414;30282 P001.0398"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02897 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-390105) 33554432, degreeTerms% "02897 1;02902 -1;05732 -1;07904 -1;07948 -1;10779 -1;10097 -1;11293 -1;13175 -1;14088 -1;10130 -1;13226 -1;11387 -1;14163 -1;14621 -1;14933 -1;15015 -1;15351 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02902 P000.0048;05732 P000.0049;07904 P000.0050;07948 P000.0051;10779 P000.0052;10097 P000.0053;11293 P000.0054;13175 P000.0055;14088 P000.0056;10130 P000.0083;13226 P000.0058;11387 P000.0059;14163 P000.0060;14621 P000.0061;14933 P000.0062;15015 P000.0063;15351 P000.0064"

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

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02897 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-794629) 67108864, degreeTerms% "02897 1;02901 -1;06422 -1;07904 -1;10238 -1;10779 -1;10437 -1;11293 -1;13647 -1;14088 -1;12597 -1;13226 -1;13714 -1;14163 -1;14700 -1;14933 -1;15189 -1;15351 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02901 P000.0048;06422 P000.0065;07904 P000.0050;10238 P000.0087;10779 P000.0052;10437 P000.0067;11293 P000.0054;13647 P000.0088;14088 P000.0056;12597 P000.0089;13226 P000.0058;13714 P000.0070;14163 P000.0060;14700 P000.0090;14933 P000.0062;15189 P000.0072;15351 P000.0064"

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

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02897 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-271211) 16777216, degreeTerms% "02897 1;02900 -1;06611 -1;07948 -1;10238 -1;10779 -1;12627 -1;13175 -1;13647 -1;14088 -1;10675 -1;11387 -1;13714 -1;14163 -1;14825 -1;15015 -1;15189 -1;15351 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02900 P000.0048;06611 P000.0073;07948 P000.0051;10238 P000.0087;10779 P000.0052;12627 P000.0074;13175 P000.0055;13647 P000.0088;14088 P000.0056;10675 P000.0075;11387 P000.0059;13714 P000.0070;14163 P000.0060;14825 P000.0076;15015 P000.0063;15189 P000.0072;15351 P000.0064"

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

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02897 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-832179) 67108864, degreeTerms% "02897 1;02899 -1;08836 -1;10097 -1;10437 -1;11293 -1;12627 -1;13175 -1;13647 -1;14088 -1;13556 -1;14621 -1;14700 -1;14933 -1;14825 -1;15015 -1;15189 -1;15351 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02899 P000.0048;08836 P000.0077;10097 P000.0053;10437 P000.0067;11293 P000.0054;12627 P000.0074;13175 P000.0055;13647 P000.0088;14088 P000.0056;13556 P000.0086;14621 P000.0061;14700 P000.0090;14933 P000.0062;14825 P000.0076;15015 P000.0063;15189 P000.0072;15351 P000.0064"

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

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02897 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-754169) 67108864, degreeTerms% "02897 1;02898 -1;08738 -1;10130 -1;12597 -1;13226 -1;10675 -1;11387 -1;13714 -1;14163 -1;13556 -1;14621 -1;14700 -1;14933 -1;14825 -1;15015 -1;15189 -1;15351 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02898 P000.0048;08738 P000.0079;10130 P000.0083;12597 P000.0089;13226 P000.0058;10675 P000.0075;11387 P000.0059;13714 P000.0070;14163 P000.0060;13556 P000.0086;14621 P000.0061;14700 P000.0090;14933 P000.0062;14825 P000.0076;15015 P000.0063;15189 P000.0072;15351 P000.0064"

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

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05726 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1247685) 67108864, degreeTerms% "05726 1;05732 -1;16382 -1;17203 -1;17211 -1;18799 -1;18350 -1;19299 -1;22441 -1;23124 -1;18356 -1;22450 -1;19315 -1;23136 -1;25730 -1;26390 -1;26403 -1;27257 -1;24605 -1;25022 -1;25032 -1;27379 -1;27697 -1;28039 -1;28862 -1;29592 -1;27709 -1;28873 -1;28052 -1;29604 -1;29875 -1;30168 -1;30180 -1;30283 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05732 P000.0049;16382 P001.0367;17203 P001.0368;17211 P001.0369;18799 P001.0370;18350 P001.0371;19299 P001.0372;22441 P001.0373;23124 P001.0374;18356 P001.0435;22450 P001.0376;19315 P001.0377;23136 P001.0378;25730 P001.0379;26390 P001.0380;26403 P001.0381;27257 P001.0382;24605 P001.0383;25022 P001.0384;25032 P001.0385;27379 P001.0386;27697 P001.0387;28039 P001.0388;28862 P001.0389;29592 P001.0390;27709 P001.0391;28873 P001.0392;28052 P001.0393;29604 P001.0394;29875 P001.0395;30168 P001.0396;30180 P001.0397;30283 P001.0398"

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

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05726 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (32407) 8388608, degreeTerms% "05726 1;05731 -1;16975 -1;17203 -1;18685 -1;18799 -1;19150 -1;19299 -1;23017 -1;23124 -1;22287 -1;22450 -1;23029 -1;23136 -1;26323 -1;26390 -1;27206 -1;27257 -1;24938 -1;25022 -1;27343 -1;27379 -1;27972 -1;28039 -1;29501 -1;29592 -1;28795 -1;28873 -1;29513 -1;29604 -1;30077 -1;30168 -1;30247 -1;30283 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05731 P000.0049;16975 P001.0399;17203 P001.0368;18685 P001.0400;18799 P001.0370;19150 P001.0401;19299 P001.0372;23017 P001.0402;23124 P001.0374;22287 P001.0403;22450 P001.0376;23029 P001.0404;23136 P001.0378;26323 P001.0405;26390 P001.0380;27206 P001.0406;27257 P001.0382;24938 P001.0407;25022 P001.0384;27343 P001.0408;27379 P001.0386;27972 P001.0409;28039 P001.0388;29501 P001.0410;29592 P001.0390;28795 P001.0411;28873 P001.0392;29513 P001.0412;29604 P001.0394;30077 P001.0413;30168 P001.0396;30247 P001.0414;30283 P001.0398"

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

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05726 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (14875) 67108864, degreeTerms% "05726 1;05730 -1;16985 -1;17211 -1;18685 -1;18799 -1;22277 -1;22441 -1;23017 -1;23124 -1;19168 -1;19315 -1;23029 -1;23136 -1;26345 -1;26403 -1;27206 -1;27257 -1;24948 -1;25032 -1;27343 -1;27379 -1;28784 -1;28862 -1;29501 -1;29592 -1;27994 -1;28052 -1;29513 -1;29604 -1;30089 -1;30180 -1;30247 -1;30283 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05730 P000.0049;16985 P001.0415;17211 P001.0369;18685 P001.0400;18799 P001.0370;22277 P001.0416;22441 P001.0373;23017 P001.0402;23124 P001.0374;19168 P001.0417;19315 P001.0377;23029 P001.0404;23136 P001.0378;26345 P001.0418;26403 P001.0381;27206 P001.0406;27257 P001.0382;24948 P001.0419;25032 P001.0385;27343 P001.0408;27379 P001.0386;28784 P001.0420;28862 P001.0389;29501 P001.0410;29592 P001.0390;27994 P001.0421;28052 P001.0393;29513 P001.0412;29604 P001.0394;30089 P001.0422;30180 P001.0397;30247 P001.0414;30283 P001.0398"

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

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05726 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-186003) 67108864, degreeTerms% "05726 1;05729 -1;18171 -1;18350 -1;19150 -1;19299 -1;22277 -1;22441 -1;23017 -1;23124 -1;25710 -1;25730 -1;26323 -1;26390 -1;26345 -1;26403 -1;27206 -1;27257 -1;27641 -1;27697 -1;27972 -1;28039 -1;28784 -1;28862 -1;29501 -1;29592 -1;29829 -1;29875 -1;30077 -1;30168 -1;30089 -1;30180 -1;30247 -1;30283 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05729 P000.0049;18171 P001.0423;18350 P001.0371;19150 P001.0401;19299 P001.0372;22277 P001.0416;22441 P001.0373;23017 P001.0402;23124 P001.0374;25710 P001.0424;25730 P001.0379;26323 P001.0405;26390 P001.0380;26345 P001.0418;26403 P001.0381;27206 P001.0406;27257 P001.0382;27641 P001.0425;27697 P001.0387;27972 P001.0409;28039 P001.0388;28784 P001.0420;28862 P001.0389;29501 P001.0410;29592 P001.0390;29829 P001.0426;29875 P001.0395;30077 P001.0413;30168 P001.0396;30089 P001.0422;30180 P001.0397;30247 P001.0414;30283 P001.0398"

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

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05726 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-185669) 33554432, degreeTerms% "05726 1;05728 -1;18175 -1;18356 -1;22287 -1;22450 -1;19168 -1;19315 -1;23029 -1;23136 -1;25710 -1;25730 -1;26323 -1;26390 -1;26345 -1;26403 -1;27206 -1;27257 -1;27661 -1;27709 -1;28795 -1;28873 -1;27994 -1;28052 -1;29513 -1;29604 -1;29829 -1;29875 -1;30077 -1;30168 -1;30089 -1;30180 -1;30247 -1;30283 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05728 P000.0049;18175 P001.0427;18356 P001.0435;22287 P001.0403;22450 P001.0376;19168 P001.0417;19315 P001.0377;23029 P001.0404;23136 P001.0378;25710 P001.0424;25730 P001.0379;26323 P001.0405;26390 P001.0380;26345 P001.0418;26403 P001.0381;27206 P001.0406;27257 P001.0382;27661 P001.0428;27709 P001.0391;28795 P001.0411;28873 P001.0392;27994 P001.0421;28052 P001.0393;29513 P001.0412;29604 P001.0394;29829 P001.0426;29875 P001.0395;30077 P001.0413;30168 P001.0396;30089 P001.0422;30180 P001.0397;30247 P001.0414;30283 P001.0398"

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

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05726 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1435301) 67108864, degreeTerms% "05726 1;05727 -1;24522 -1;24605 -1;24938 -1;25022 -1;24948 -1;25032 -1;27343 -1;27379 -1;27641 -1;27697 -1;27972 -1;28039 -1;28784 -1;28862 -1;29501 -1;29592 -1;27661 -1;27709 -1;28795 -1;28873 -1;27994 -1;28052 -1;29513 -1;29604 -1;29829 -1;29875 -1;30077 -1;30168 -1;30089 -1;30180 -1;30247 -1;30283 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05727 P000.0049;24522 P001.0429;24605 P001.0383;24938 P001.0407;25022 P001.0384;24948 P001.0419;25032 P001.0385;27343 P001.0408;27379 P001.0386;27641 P001.0425;27697 P001.0387;27972 P001.0409;28039 P001.0388;28784 P001.0420;28862 P001.0389;29501 P001.0410;29592 P001.0390;27661 P001.0428;27709 P001.0391;28795 P001.0411;28873 P001.0392;27994 P001.0421;28052 P001.0393;29513 P001.0412;29604 P001.0394;29829 P001.0426;29875 P001.0395;30077 P001.0413;30168 P001.0396;30089 P001.0422;30180 P001.0397;30247 P001.0414;30283 P001.0398"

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

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02918 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2678109) 67108864, degreeTerms% "02918 1;02923 -1;05739 -1;07910 -1;07942 -1;10793 -1;10104 -1;11300 -1;13182 -1;14101 -1;10137 -1;13219 -1;11380 -1;14149 -1;14633 -1;14954 -1;15008 -1;15358 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02923 P000.0048;05739 P000.0049;07910 P000.0050;07942 P000.0051;10793 P000.0052;10104 P000.0053;11300 P000.0054;13182 P000.0055;14101 P000.0056;10137 P000.0057;13219 P000.0058;11380 P000.0059;14149 P000.0060;14633 P000.0061;14954 P000.0062;15008 P000.0063;15358 P000.0064"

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

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02918 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-4191469) 67108864, degreeTerms% "02918 1;02922 -1;06457 -1;07910 -1;10245 -1;10793 -1;10465 -1;11300 -1;13654 -1;14101 -1;12670 -1;13219 -1;13700 -1;14149 -1;14718 -1;14954 -1;15196 -1;15358 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02922 P000.0048;06457 P000.0065;07910 P000.0050;10245 P000.0087;10793 P000.0052;10465 P000.0067;11300 P000.0054;13654 P000.0088;14101 P000.0056;12670 P000.0069;13219 P000.0058;13700 P000.0070;14149 P000.0060;14718 P000.0090;14954 P000.0062;15196 P000.0072;15358 P000.0064"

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

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02918 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-700325) 67108864, degreeTerms% "02918 1;02921 -1;06527 -1;07942 -1;10245 -1;10793 -1;12631 -1;13182 -1;13654 -1;14101 -1;10598 -1;11380 -1;13700 -1;14149 -1;14804 -1;15008 -1;15196 -1;15358 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02921 P000.0048;06527 P000.0073;07942 P000.0051;10245 P000.0087;10793 P000.0052;12631 P000.0095;13182 P000.0055;13654 P000.0088;14101 P000.0056;10598 P000.0075;11380 P000.0059;13700 P000.0070;14149 P000.0060;14804 P000.0096;15008 P000.0063;15196 P000.0072;15358 P000.0064"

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

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02918 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-862391) 67108864, degreeTerms% "02918 1;02920 -1;08731 -1;10104 -1;10465 -1;11300 -1;12631 -1;13182 -1;13654 -1;14101 -1;13549 -1;14633 -1;14718 -1;14954 -1;14804 -1;15008 -1;15196 -1;15358 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02920 P000.0048;08731 P000.0077;10104 P000.0053;10465 P000.0067;11300 P000.0054;12631 P000.0095;13182 P000.0055;13654 P000.0088;14101 P000.0056;13549 P000.0078;14633 P000.0061;14718 P000.0090;14954 P000.0062;14804 P000.0096;15008 P000.0063;15196 P000.0072;15358 P000.0064"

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

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02918 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1227859) 33554432, degreeTerms% "02918 1;02919 -1;08864 -1;10137 -1;12670 -1;13219 -1;10598 -1;11380 -1;13700 -1;14149 -1;13549 -1;14633 -1;14718 -1;14954 -1;14804 -1;15008 -1;15196 -1;15358 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02919 P000.0048;08864 P000.0079;10137 P000.0057;12670 P000.0069;13219 P000.0058;10598 P000.0075;11380 P000.0059;13700 P000.0070;14149 P000.0060;13549 P000.0078;14633 P000.0061;14718 P000.0090;14954 P000.0062;14804 P000.0096;15008 P000.0063;15196 P000.0072;15358 P000.0064"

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

end EN.Certificate.ReplayDegreeRows.Rows06128
end
