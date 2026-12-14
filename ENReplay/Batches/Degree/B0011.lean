module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import EN.Certificate.ReplayDegreeDirect
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00704

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01694 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-287937) 4194304, degreeTerms% "01694 1;01695 -1;07438 -1;07781 -1;07841 -1;08107 -1;10929 -1;11115 -1;11196 -1;11525 -1;10956 -1;11170 -1;11230 -1;11577 -1;11761 -1;11787 -1;11822 -1;11882 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01695 P002.0763;07438 P002.0864;07781 P002.0840;07841 P002.0854;08107 P002.0841;10929 P002.0861;11115 P002.0842;11196 P002.0855;11525 P002.0843;10956 P002.0865;11170 P002.0848;11230 P002.0858;11577 P002.0849;11761 P002.0863;11787 P002.0850;11822 P002.0859;11882 P002.0851"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01710 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (22710315) 67108864, degreeTerms% "01710 1;01721 -1;04324 -1;04453 -1;07723 -2;08078 -2;11122 -1;11532 -1;07788 -1;08113 -1;11128 -2;11538 -2;11793 -1;11888 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01721 P002.0709;04324 P002.0836;04453 P002.0837;07723 P002.0838;08078 P002.0839;07723 P002.0840;08078 P002.0841;11122 P002.0842;11532 P002.0843;07788 P002.0844;08113 P002.0845;11128 P002.0846;11538 P002.0847;11128 P002.0848;11538 P002.0849;11793 P002.0850;11888 P002.0851"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01710 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-37987961705127531605050720047514389) 769798574096995499270493975309451264, degreeTerms% "01710 1;01717 -1;04366 -1;04453 -1;07828 -2;08078 -2;11203 -1;11532 -1;07848 -1;08113 -1;11209 -2;11538 -2;11827 -1;11888 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01717 P002.0709;04366 P002.0852;04453 P002.0837;07828 P002.0853;08078 P002.0839;07828 P002.0854;08078 P002.0841;11203 P002.0855;11532 P002.0843;07848 P002.0856;08113 P002.0845;11209 P002.0857;11538 P002.0847;11209 P002.0858;11538 P002.0849;11827 P002.0859;11888 P002.0851"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01710 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (7781923) 67108864, degreeTerms% "01710 1;01713 -1;07413 -1;07723 -1;07828 -1;08078 -1;10933 -1;11122 -1;11203 -1;11532 -1;10939 -1;11128 -1;11209 -1;11538 -1;11764 -1;11793 -1;11827 -1;11888 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01713 P002.0866;07413 P002.0860;07723 P002.0838;07828 P002.0853;08078 P002.0839;10933 P002.0861;11122 P002.0842;11203 P002.0855;11532 P002.0843;10939 P002.0862;11128 P002.0846;11209 P002.0857;11538 P002.0847;11764 P002.0867;11793 P002.0850;11827 P002.0859;11888 P002.0851"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01710 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (7781923) 67108864, degreeTerms% "01710 1;01713 -1;07413 -1;07723 -1;07828 -1;08078 -1;10933 -1;11122 -1;11203 -1;11532 -1;10939 -1;11128 -1;11209 -1;11538 -1;11764 -1;11793 -1;11827 -1;11888 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01713 P002.0866;07413 P002.0860;07723 P002.0838;07828 P002.0853;08078 P002.0839;10933 P002.0861;11122 P002.0842;11203 P002.0855;11532 P002.0843;10939 P002.0862;11128 P002.0846;11209 P002.0857;11538 P002.0847;11764 P002.0867;11793 P002.0850;11827 P002.0859;11888 P002.0851"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01710 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2466404437098093080139438546333345901) 13856374333745918986868891555570122752, degreeTerms% "01710 1;01711 -1;07445 -1;07788 -1;07848 -1;08113 -1;10939 -2;11128 -2;11209 -2;11538 -2;11764 -1;11793 -1;11827 -1;11888 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01711 P002.0709;07445 P002.0868;07788 P002.0844;07848 P002.0856;08113 P002.0845;10939 P002.0862;11128 P002.0846;11209 P002.0857;11538 P002.0847;10939 P002.0865;11128 P002.0848;11209 P002.0858;11538 P002.0849;11764 P002.0867;11793 P002.0850;11827 P002.0859;11888 P002.0851"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01726 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-346115107746142233155762061906108457) 13856374333745918986868891555570122752, degreeTerms% "01726 1;01733 -1;04336 -1;04458 -1;07730 -1;08085 -1;07801 -2;08118 -2;11135 -2;11545 -2;11183 -1;11583 -1;11809 -1;11894 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01733 P002.0869;04336 P002.0836;04458 P002.0837;07730 P002.0838;08085 P002.0839;07801 P002.0840;08118 P002.0841;11135 P002.0842;11545 P002.0843;07801 P002.0844;08118 P002.0845;11135 P002.0846;11545 P002.0847;11183 P002.0848;11583 P002.0849;11809 P002.0850;11894 P002.0851"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01726 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-838147) 33554432, degreeTerms% "01726 1;01733 -1;04336 -1;04458 -1;07730 -1;08085 -1;07801 -2;08118 -2;11135 -2;11545 -2;11183 -1;11583 -1;11809 -1;11894 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01733 P002.0869;04336 P002.0836;04458 P002.0837;07730 P002.0838;08085 P002.0839;07801 P002.0840;08118 P002.0841;11135 P002.0842;11545 P002.0843;07801 P002.0844;08118 P002.0845;11135 P002.0846;11545 P002.0847;11183 P002.0848;11583 P002.0849;11809 P002.0850;11894 P002.0851"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01726 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (819919699906716303970104495730272697) 6928187166872959493434445777785061376, degreeTerms% "01726 1;01730 -1;07420 -1;07730 -2;08085 -1;10933 -2;11135 -4;11545 -2;11764 -1;11809 -2;11894 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01730 P002.0709;07420 P002.0860;07730 P002.0838;07730 P002.0853;08085 P002.0839;10933 P002.0870;11135 P002.0842;11135 P002.0855;11545 P002.0843;10933 P002.0871;11135 P002.0846;11135 P002.0857;11545 P002.0847;11764 P002.0863;11809 P002.0850;11809 P002.0859;11894 P002.0851"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01726 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-367311) 67108864, degreeTerms% "01726 1;01727 -1;07451 -1;07801 -2;08118 -1;10933 -1;11135 -2;11545 -1;10962 -1;11183 -2;11583 -1;11764 -1;11809 -2;11894 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01727 P002.0763;07451 P002.0864;07801 P002.0840;07801 P002.0854;08118 P002.0841;10933 P002.0870;11135 P002.0842;11135 P002.0855;11545 P002.0843;10962 P002.0865;11183 P002.0848;11183 P002.0858;11583 P002.0849;11764 P002.0863;11809 P002.0850;11809 P002.0859;11894 P002.0851"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01726 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-367311) 67108864, degreeTerms% "01726 1;01727 -1;07451 -1;07801 -2;08118 -1;10933 -1;11135 -2;11545 -1;10962 -1;11183 -2;11583 -1;11764 -1;11809 -2;11894 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01727 P002.0763;07451 P002.0864;07801 P002.0840;07801 P002.0854;08118 P002.0841;10933 P002.0870;11135 P002.0842;11135 P002.0855;11545 P002.0843;10962 P002.0865;11183 P002.0848;11183 P002.0858;11583 P002.0849;11764 P002.0863;11809 P002.0850;11809 P002.0859;11894 P002.0851"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01738 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (771271165800826293324779805911) 5070602400912917605986812821504, degreeTerms% "01738 1;01745 -1;04342 -1;04462 -1;07736 -1;08094 -2;07794 -1;11142 -1;11551 -1;07808 -1;08123 -1;11149 -1;11556 -2;11176 -1;11815 -1;11899 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01745 P002.0872;04342 P002.0836;04462 P002.0837;07736 P002.0838;08094 P002.0839;07794 P002.0840;08094 P002.0873;11142 P002.0842;11551 P002.0843;07808 P002.0844;08123 P002.0845;11149 P002.0846;11556 P002.0847;11176 P002.0848;11556 P002.0874;11815 P002.0850;11899 P002.0851"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01738 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (10207691) 67108864, degreeTerms% "01738 1;01745 -1;04342 -1;04462 -1;07794 -1;08094 -2;07736 -1;11142 -1;11551 -1;07808 -1;08123 -1;11176 -1;11556 -2;11149 -1;11815 -1;11899 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01745 P002.0872;04342 P002.0836;04462 P002.0837;07736 P002.0838;08094 P002.0839;07794 P002.0840;08094 P002.0873;11142 P002.0842;11551 P002.0843;07808 P002.0844;08123 P002.0845;11149 P002.0846;11556 P002.0847;11176 P002.0848;11556 P002.0874;11815 P002.0850;11899 P002.0851"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01738 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (12096054328510274262484491205757) 141976867225561692967630759002112, degreeTerms% "01738 1;01741 -1;07425 -1;07736 -1;07794 -1;08094 -1;10946 -1;11142 -2;11551 -1;10949 -1;11149 -1;11176 -1;11556 -1;11769 -1;11815 -2;11899 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01741 P002.0872;07425 P002.0860;07736 P002.0838;07794 P002.0853;08094 P002.0839;10946 P002.0861;11142 P002.0842;11142 P002.0875;11551 P002.0843;10949 P002.0862;11149 P002.0846;11176 P002.0857;11556 P002.0847;11769 P002.0863;11815 P002.0850;11815 P002.0876;11899 P002.0851"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01738 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (5717493) 67108864, degreeTerms% "01738 1;01741 -1;07425 -1;07794 -1;07736 -1;08094 -1;10946 -1;11142 -2;11551 -1;10949 -1;11176 -1;11149 -1;11556 -1;11769 -1;11815 -2;11899 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01741 P002.0872;07425 P002.0860;07736 P002.0838;07794 P002.0853;08094 P002.0839;10946 P002.0861;11142 P002.0842;11142 P002.0875;11551 P002.0843;10949 P002.0862;11149 P002.0846;11176 P002.0857;11556 P002.0847;11769 P002.0863;11815 P002.0850;11815 P002.0876;11899 P002.0851"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01738 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-32136450360114717157016635583043) 141976867225561692967630759002112, degreeTerms% "01738 1;01739 -1;07457 -1;07808 -2;08123 -1;10949 -2;11149 -2;11176 -2;11556 -2;11769 -1;11815 -2;11899 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01739 P002.0709;07457 P002.0868;07808 P002.0844;07808 P002.0877;08123 P002.0845;10949 P002.0862;11149 P002.0846;11176 P002.0857;11556 P002.0847;10949 P002.0878;11176 P002.0848;11149 P002.0858;11556 P002.0874;11769 P002.0863;11815 P002.0850;11815 P002.0876;11899 P002.0851"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00704
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00720

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01751 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-411247) 67108864, degreeTerms% "01751 1;01755 -1;04372 -1;04466 -1;07867 -3;08137 -3;11256 -3;11606 -3;11832 -1;11904 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01755 P002.0879;04372 P002.0880;04466 P002.0881;07867 P002.0882;08137 P002.0883;07867 P002.0884;08137 P002.0885;11256 P002.0886;11606 P002.0887;07867 P002.0888;08137 P002.0889;11256 P002.0890;11606 P002.0891;11256 P002.0892;11606 P002.0893;11832 P002.0894;11904 P002.0895"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01751 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-411247) 67108864, degreeTerms% "01751 1;01755 -1;04372 -1;04466 -1;07867 -3;08137 -3;11256 -3;11606 -3;11832 -1;11904 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01755 P002.0879;04372 P002.0880;04466 P002.0881;07867 P002.0882;08137 P002.0883;07867 P002.0884;08137 P002.0885;11256 P002.0886;11606 P002.0887;07867 P002.0888;08137 P002.0889;11256 P002.0890;11606 P002.0891;11256 P002.0892;11606 P002.0893;11832 P002.0894;11904 P002.0895"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01751 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-591941) 67108864, degreeTerms% "01751 1;01752 -1;07474 -1;07867 -2;08137 -1;10971 -2;11256 -4;11606 -2;11772 -1;11832 -2;11904 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01752 P002.0896;07474 P002.0897;07867 P002.0882;07867 P002.0898;08137 P002.0883;10971 P002.0899;11256 P002.0886;11256 P002.0900;11606 P002.0887;10971 P002.0901;11256 P002.0890;11256 P002.0902;11606 P002.0891;11772 P002.0903;11832 P002.0894;11832 P002.0904;11904 P002.0895"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01751 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-591941) 67108864, degreeTerms% "01751 1;01752 -1;07474 -1;07867 -2;08137 -1;10971 -2;11256 -4;11606 -2;11772 -1;11832 -2;11904 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01752 P002.0896;07474 P002.0897;07867 P002.0882;07867 P002.0898;08137 P002.0883;10971 P002.0899;11256 P002.0886;11256 P002.0900;11606 P002.0887;10971 P002.0901;11256 P002.0890;11256 P002.0902;11606 P002.0891;11772 P002.0903;11832 P002.0894;11832 P002.0904;11904 P002.0895"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01751 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-591941) 67108864, degreeTerms% "01751 1;01752 -1;07474 -1;07867 -2;08137 -1;10971 -2;11256 -4;11606 -2;11772 -1;11832 -2;11904 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01752 P002.0896;07474 P002.0897;07867 P002.0882;07867 P002.0898;08137 P002.0883;10971 P002.0899;11256 P002.0886;11256 P002.0900;11606 P002.0887;10971 P002.0901;11256 P002.0890;11256 P002.0902;11606 P002.0891;11772 P002.0903;11832 P002.0894;11832 P002.0904;11904 P002.0895"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01759 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (2149935) 67108864, degreeTerms% "01759 1;01770 -1;04377 -1;04469 -1;07873 -1;08141 -1;07885 -2;08147 -2;11268 -2;11617 -2;11275 -1;11624 -1;11841 -1;11912 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01770 P002.0769;04377 P002.0880;04469 P002.0881;07873 P002.0882;08141 P002.0883;07885 P002.0884;08147 P002.0885;11268 P002.0886;11617 P002.0887;07885 P002.0888;08147 P002.0889;11268 P002.0890;11617 P002.0891;11275 P002.0892;11624 P002.0893;11841 P002.0894;11912 P002.0895"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01759 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3431) 8388608, degreeTerms% "01759 1;01766 -1;04388 -1;04469 -1;07892 -1;08141 -1;07898 -2;08147 -2;11281 -2;11617 -2;11288 -1;11624 -1;11847 -1;11912 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01766 P002.0769;04388 P002.0905;04469 P002.0881;07892 P002.0898;08141 P002.0883;07898 P002.0906;08147 P002.0885;11281 P002.0900;11617 P002.0887;07898 P002.0907;08147 P002.0889;11281 P002.0902;11617 P002.0891;11288 P002.0908;11624 P002.0893;11847 P002.0904;11912 P002.0895"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01759 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (670267) 67108864, degreeTerms% "01759 1;01763 -1;07479 -1;07873 -1;07892 -1;08141 -1;10976 -2;11268 -2;11281 -2;11617 -2;11776 -1;11841 -1;11847 -1;11912 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01763 P002.0769;07479 P002.0897;07873 P002.0882;07892 P002.0898;08141 P002.0883;10976 P002.0899;11268 P002.0886;11281 P002.0900;11617 P002.0887;10976 P002.0901;11268 P002.0890;11281 P002.0902;11617 P002.0891;11776 P002.0903;11841 P002.0894;11847 P002.0904;11912 P002.0895"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01759 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-261487) 8388608, degreeTerms% "01759 1;01760 -1;07485 -1;07885 -1;07898 -1;08147 -1;10976 -1;11268 -1;11281 -1;11617 -1;10983 -1;11275 -1;11288 -1;11624 -1;11776 -1;11841 -1;11847 -1;11912 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01760 P002.0909;07485 P002.0910;07885 P002.0884;07898 P002.0906;08147 P002.0885;10976 P002.0899;11268 P002.0886;11281 P002.0900;11617 P002.0887;10983 P002.0911;11275 P002.0892;11288 P002.0908;11624 P002.0893;11776 P002.0903;11841 P002.0894;11847 P002.0904;11912 P002.0895"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01759 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-261487) 8388608, degreeTerms% "01759 1;01760 -1;07485 -1;07885 -1;07898 -1;08147 -1;10976 -1;11268 -1;11281 -1;11617 -1;10983 -1;11275 -1;11288 -1;11624 -1;11776 -1;11841 -1;11847 -1;11912 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01760 P002.0909;07485 P002.0910;07885 P002.0884;07898 P002.0906;08147 P002.0885;10976 P002.0899;11268 P002.0886;11281 P002.0900;11617 P002.0887;10983 P002.0911;11275 P002.0892;11288 P002.0908;11624 P002.0893;11776 P002.0903;11841 P002.0894;11847 P002.0904;11912 P002.0895"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01775 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (658147) 33554432, degreeTerms% "01775 1;01786 -1;04394 -1;04474 -1;07911 -1;08157 -1;07981 -2;08197 -2;11340 -2;11680 -2;11395 -1;11732 -1;11859 -1;11923 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01786 P002.0769;04394 P002.0880;04474 P002.0881;07911 P002.0882;08157 P002.0883;07981 P002.0884;08197 P002.0885;11340 P002.0886;11680 P002.0887;07981 P002.0888;08197 P002.0889;11340 P002.0890;11680 P002.0891;11395 P002.0892;11732 P002.0893;11859 P002.0894;11923 P002.0895"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01775 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2149015) 67108864, degreeTerms% "01775 1;01782 -1;04436 -1;04474 -1;08022 -1;08157 -1;08041 -2;08197 -2;11421 -2;11680 -2;11455 -1;11732 -1;11882 -1;11923 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01782 P002.0769;04436 P002.0905;04474 P002.0881;08022 P002.0898;08157 P002.0883;08041 P002.0906;08197 P002.0885;11421 P002.0900;11680 P002.0887;08041 P002.0907;08197 P002.0889;11421 P002.0902;11680 P002.0891;11455 P002.0908;11732 P002.0893;11882 P002.0904;11923 P002.0895"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01775 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1492137) 33554432, degreeTerms% "01775 1;01779 -1;07497 -1;07911 -1;08022 -1;08157 -1;10995 -2;11340 -2;11421 -2;11680 -2;11787 -1;11859 -1;11882 -1;11923 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01779 P002.0769;07497 P002.0897;07911 P002.0882;08022 P002.0898;08157 P002.0883;10995 P002.0899;11340 P002.0886;11421 P002.0900;11680 P002.0887;10995 P002.0901;11340 P002.0890;11421 P002.0902;11680 P002.0891;11787 P002.0903;11859 P002.0894;11882 P002.0904;11923 P002.0895"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01775 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2313157) 67108864, degreeTerms% "01775 1;01776 -1;07528 -1;07981 -1;08041 -1;08197 -1;10995 -1;11340 -1;11421 -1;11680 -1;11047 -1;11395 -1;11455 -1;11732 -1;11787 -1;11859 -1;11882 -1;11923 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01776 P002.0909;07528 P002.0910;07981 P002.0884;08041 P002.0906;08197 P002.0885;10995 P002.0899;11340 P002.0886;11421 P002.0900;11680 P002.0887;11047 P002.0911;11395 P002.0892;11455 P002.0908;11732 P002.0893;11787 P002.0903;11859 P002.0894;11882 P002.0904;11923 P002.0895"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01775 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2313157) 67108864, degreeTerms% "01775 1;01776 -1;07528 -1;07981 -1;08041 -1;08197 -1;10995 -1;11340 -1;11421 -1;11680 -1;11047 -1;11395 -1;11455 -1;11732 -1;11787 -1;11859 -1;11882 -1;11923 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01776 P002.0909;07528 P002.0910;07981 P002.0884;08041 P002.0906;08197 P002.0885;10995 P002.0899;11340 P002.0886;11421 P002.0900;11680 P002.0887;11047 P002.0911;11395 P002.0892;11455 P002.0908;11732 P002.0893;11787 P002.0903;11859 P002.0894;11882 P002.0904;11923 P002.0895"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01791 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-568061) 33554432, degreeTerms% "01791 1;01802 -1;04400 -1;04479 -1;07923 -2;08168 -2;11347 -1;11687 -1;07988 -1;08203 -1;11353 -2;11693 -2;11864 -1;11928 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01802 P002.0769;04400 P002.0880;04479 P002.0881;07923 P002.0882;08168 P002.0883;07923 P002.0884;08168 P002.0885;11347 P002.0886;11687 P002.0887;07988 P002.0888;08203 P002.0889;11353 P002.0890;11693 P002.0891;11353 P002.0892;11693 P002.0893;11864 P002.0894;11928 P002.0895"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00720
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00736

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01791 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-672263) 16777216, degreeTerms% "01791 1;01798 -1;04442 -1;04479 -1;08028 -2;08168 -2;11428 -1;11687 -1;08048 -1;08203 -1;11434 -2;11693 -2;11888 -1;11928 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01798 P002.0769;04442 P002.0905;04479 P002.0881;08028 P002.0898;08168 P002.0883;08028 P002.0906;08168 P002.0885;11428 P002.0900;11687 P002.0887;08048 P002.0907;08203 P002.0889;11434 P002.0902;11693 P002.0891;11434 P002.0908;11693 P002.0893;11888 P002.0904;11928 P002.0895"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01791 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-722913) 33554432, degreeTerms% "01791 1;01794 -1;07503 -1;07923 -1;08028 -1;08168 -1;11002 -1;11347 -1;11428 -1;11687 -1;11008 -1;11353 -1;11434 -1;11693 -1;11793 -1;11864 -1;11888 -1;11928 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01794 P002.0912;07503 P002.0897;07923 P002.0882;08028 P002.0898;08168 P002.0883;11002 P002.0899;11347 P002.0886;11428 P002.0900;11687 P002.0887;11008 P002.0901;11353 P002.0890;11434 P002.0902;11693 P002.0891;11793 P002.0903;11864 P002.0894;11888 P002.0904;11928 P002.0895"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01791 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-722913) 33554432, degreeTerms% "01791 1;01794 -1;07503 -1;07923 -1;08028 -1;08168 -1;11002 -1;11347 -1;11428 -1;11687 -1;11008 -1;11353 -1;11434 -1;11693 -1;11793 -1;11864 -1;11888 -1;11928 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01794 P002.0912;07503 P002.0897;07923 P002.0882;08028 P002.0898;08168 P002.0883;11002 P002.0899;11347 P002.0886;11428 P002.0900;11687 P002.0887;11008 P002.0901;11353 P002.0890;11434 P002.0902;11693 P002.0891;11793 P002.0903;11864 P002.0894;11888 P002.0904;11928 P002.0895"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01791 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-8208105) 67108864, degreeTerms% "01791 1;01792 -1;07535 -1;07988 -1;08048 -1;08203 -1;11008 -2;11353 -2;11434 -2;11693 -2;11793 -1;11864 -1;11888 -1;11928 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01792 P002.0769;07535 P002.0913;07988 P002.0888;08048 P002.0907;08203 P002.0889;11008 P002.0901;11353 P002.0890;11434 P002.0902;11693 P002.0891;11008 P002.0911;11353 P002.0892;11434 P002.0908;11693 P002.0893;11793 P002.0903;11864 P002.0894;11888 P002.0904;11928 P002.0895"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01807 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-850495) 33554432, degreeTerms% "01807 1;01814 -1;04412 -1;04484 -1;07930 -1;08175 -1;08001 -2;08208 -2;11360 -2;11700 -2;11408 -1;11738 -1;11869 -1;11933 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01814 P002.0879;04412 P002.0880;04484 P002.0881;07930 P002.0882;08175 P002.0883;08001 P002.0884;08208 P002.0885;11360 P002.0886;11700 P002.0887;08001 P002.0888;08208 P002.0889;11360 P002.0890;11700 P002.0891;11408 P002.0892;11738 P002.0893;11869 P002.0894;11933 P002.0895"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01807 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-850495) 33554432, degreeTerms% "01807 1;01814 -1;04412 -1;04484 -1;07930 -1;08175 -1;08001 -2;08208 -2;11360 -2;11700 -2;11408 -1;11738 -1;11869 -1;11933 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01814 P002.0879;04412 P002.0880;04484 P002.0881;07930 P002.0882;08175 P002.0883;08001 P002.0884;08208 P002.0885;11360 P002.0886;11700 P002.0887;08001 P002.0888;08208 P002.0889;11360 P002.0890;11700 P002.0891;11408 P002.0892;11738 P002.0893;11869 P002.0894;11933 P002.0895"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01807 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (22183) 2097152, degreeTerms% "01807 1;01811 -1;07510 -1;07930 -2;08175 -1;11015 -2;11360 -4;11700 -2;11799 -1;11869 -2;11933 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01811 P002.0769;07510 P002.0897;07930 P002.0882;07930 P002.0898;08175 P002.0883;11015 P002.0899;11360 P002.0886;11360 P002.0900;11700 P002.0887;11015 P002.0901;11360 P002.0890;11360 P002.0902;11700 P002.0891;11799 P002.0903;11869 P002.0894;11869 P002.0904;11933 P002.0895"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01807 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1020263) 67108864, degreeTerms% "01807 1;01808 -1;07541 -1;08001 -2;08208 -1;11015 -1;11360 -2;11700 -1;11053 -1;11408 -2;11738 -1;11799 -1;11869 -2;11933 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01808 P002.0909;07541 P002.0910;08001 P002.0884;08001 P002.0906;08208 P002.0885;11015 P002.0899;11360 P002.0886;11360 P002.0900;11700 P002.0887;11053 P002.0911;11408 P002.0892;11408 P002.0908;11738 P002.0893;11799 P002.0903;11869 P002.0894;11869 P002.0904;11933 P002.0895"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01807 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1020263) 67108864, degreeTerms% "01807 1;01808 -1;07541 -1;08001 -2;08208 -1;11015 -1;11360 -2;11700 -1;11053 -1;11408 -2;11738 -1;11799 -1;11869 -2;11933 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01808 P002.0909;07541 P002.0910;08001 P002.0884;08001 P002.0906;08208 P002.0885;11015 P002.0899;11360 P002.0886;11360 P002.0900;11700 P002.0887;11053 P002.0911;11408 P002.0892;11408 P002.0908;11738 P002.0893;11799 P002.0903;11869 P002.0894;11869 P002.0904;11933 P002.0895"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01819 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-521091) 16777216, degreeTerms% "01819 1;01826 -1;04418 -1;04488 -1;07936 -1;08184 -2;07994 -1;11367 -1;11706 -1;08008 -1;08213 -1;11374 -1;11711 -2;11401 -1;11875 -1;11938 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01826 P002.0914;04418 P002.0880;04488 P002.0881;07936 P002.0882;08184 P002.0883;07994 P002.0884;08184 P002.0915;11367 P002.0886;11706 P002.0887;08008 P002.0888;08213 P002.0889;11374 P002.0890;11711 P002.0891;11401 P002.0892;11711 P002.0916;11875 P002.0894;11938 P002.0895"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01819 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-521091) 16777216, degreeTerms% "01819 1;01826 -1;04418 -1;04488 -1;07994 -1;08184 -2;07936 -1;11367 -1;11706 -1;08008 -1;08213 -1;11401 -1;11711 -2;11374 -1;11875 -1;11938 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01826 P002.0914;04418 P002.0880;04488 P002.0881;07936 P002.0882;08184 P002.0883;07994 P002.0884;08184 P002.0915;11367 P002.0886;11706 P002.0887;08008 P002.0888;08213 P002.0889;11374 P002.0890;11711 P002.0891;11401 P002.0892;11711 P002.0916;11875 P002.0894;11938 P002.0895"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01819 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (127961) 16777216, degreeTerms% "01819 1;01822 -1;07515 -1;07936 -1;07994 -1;08184 -1;11021 -1;11367 -2;11706 -1;11026 -1;11374 -1;11401 -1;11711 -1;11804 -1;11875 -2;11938 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01822 P002.0914;07515 P002.0897;07936 P002.0882;07994 P002.0898;08184 P002.0883;11021 P002.0899;11367 P002.0886;11367 P002.0917;11706 P002.0887;11026 P002.0901;11374 P002.0890;11401 P002.0902;11711 P002.0891;11804 P002.0903;11875 P002.0894;11875 P002.0918;11938 P002.0895"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01819 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (127961) 16777216, degreeTerms% "01819 1;01822 -1;07515 -1;07994 -1;07936 -1;08184 -1;11021 -1;11367 -2;11706 -1;11026 -1;11401 -1;11374 -1;11711 -1;11804 -1;11875 -2;11938 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01822 P002.0914;07515 P002.0897;07936 P002.0882;07994 P002.0898;08184 P002.0883;11021 P002.0899;11367 P002.0886;11367 P002.0917;11706 P002.0887;11026 P002.0901;11374 P002.0890;11401 P002.0902;11711 P002.0891;11804 P002.0903;11875 P002.0894;11875 P002.0918;11938 P002.0895"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01819 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4091339) 33554432, degreeTerms% "01819 1;01820 -1;07547 -1;08008 -2;08213 -1;11026 -2;11374 -2;11401 -2;11711 -2;11804 -1;11875 -2;11938 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01820 P002.0769;07547 P002.0913;08008 P002.0888;08008 P002.0919;08213 P002.0889;11026 P002.0901;11374 P002.0890;11401 P002.0902;11711 P002.0891;11026 P002.0920;11401 P002.0892;11374 P002.0908;11711 P002.0916;11804 P002.0903;11875 P002.0894;11875 P002.0918;11938 P002.0895"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00399 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-83707) 4194304, degreeTerms% "00399 1;00400 -1;01843 -1;02427 -1;02623 -2;02927 -2;03219 -1;03465 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00400 P001.0481;01843 P001.0537;02427 P001.0577;02623 P001.0573;02927 P001.0528;02623 P001.0536;02927 P001.0570;03219 P001.0534;03465 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00399 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2160269) 67108864, degreeTerms% "00399 1;00412 -1;00944 -1;02427 -1;01621 -2;02927 -2;02362 -1;03465 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00412 P001.0481;00944 P001.0523;01621 P001.0524;01621 P001.0525;02362 P001.0526;02427 P001.0577;02927 P001.0528;02927 P001.0570;03465 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00736
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00752

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00399 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-593889) 16777216, degreeTerms% "00399 1;00403 -1;01239 -1;02623 -1;01621 -1;02927 -1;02150 -1;03219 -1;02362 -1;03465 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00403 P001.0571;01239 P001.0572;01621 P001.0524;02150 P001.0532;02362 P001.0526;02623 P001.0573;02927 P001.0528;03219 P001.0534;03465 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00399 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-593889) 16777216, degreeTerms% "00399 1;00403 -1;01239 -1;02623 -1;01621 -1;02927 -1;02150 -1;03219 -1;02362 -1;03465 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00403 P001.0571;01239 P001.0572;01621 P001.0524;02150 P001.0532;02362 P001.0526;02623 P001.0573;02927 P001.0528;03219 P001.0534;03465 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01832 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-892653) 16777216, degreeTerms% "01832 1;01843 -1;04492 -1;06069 -1;06207 -2;08656 -2;09088 -1;12019 -1;12319 -1;12372 -1;12545 -2;12671 -2;12960 -1;13319 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01843 P002.0921;04492 P002.0922;06069 P002.0923;06207 P002.0924;08656 P002.0925;06207 P002.0926;08656 P002.0927;09088 P002.0928;12019 P002.0929;12319 P002.0930;12372 P002.0931;12545 P002.0932;12671 P002.0933;12545 P002.0934;12671 P002.0935;12960 P002.0936;13319 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01832 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3638729) 67108864, degreeTerms% "01832 1;01839 -1;04751 -1;06069 -1;07129 -2;08656 -2;11943 -1;12019 -1;07246 -1;12372 -1;09904 -2;12671 -2;13105 -1;13319 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01839 P002.0921;04751 P002.0938;06069 P002.0923;07129 P002.0939;08656 P002.0925;07129 P002.0940;08656 P002.0927;11943 P002.0941;12019 P002.0929;07246 P002.0942;12372 P002.0931;09904 P002.0943;12671 P002.0933;09904 P002.0944;12671 P002.0935;13105 P002.0945;13319 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01832 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (140501) 8388608, degreeTerms% "01832 1;01835 -1;05171 -1;06207 -1;07129 -1;08656 -1;08538 -1;09088 -1;11943 -1;12019 -1;09534 -1;12545 -1;09904 -1;12671 -1;12796 -1;12960 -1;13105 -1;13319 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01835 P002.0946;05171 P002.0947;06207 P002.0924;07129 P002.0939;08656 P002.0925;08538 P002.0948;09088 P002.0928;11943 P002.0941;12019 P002.0929;09534 P002.0949;12545 P002.0932;09904 P002.0943;12671 P002.0933;12796 P002.0950;12960 P002.0936;13105 P002.0945;13319 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01832 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (140501) 8388608, degreeTerms% "01832 1;01835 -1;05171 -1;06207 -1;07129 -1;08656 -1;08538 -1;09088 -1;11943 -1;12019 -1;09534 -1;12545 -1;09904 -1;12671 -1;12796 -1;12960 -1;13105 -1;13319 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01835 P002.0946;05171 P002.0947;06207 P002.0924;07129 P002.0939;08656 P002.0925;08538 P002.0948;09088 P002.0928;11943 P002.0941;12019 P002.0929;09534 P002.0949;12545 P002.0932;09904 P002.0943;12671 P002.0933;12796 P002.0950;12960 P002.0936;13105 P002.0945;13319 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01832 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-5078481) 67108864, degreeTerms% "01832 1;01833 -1;06051 -1;12319 -1;07246 -1;12372 -1;09534 -2;12545 -2;09904 -2;12671 -2;12796 -1;12960 -1;13105 -1;13319 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01833 P002.0921;06051 P002.0951;12319 P002.0930;07246 P002.0942;12372 P002.0931;09534 P002.0949;12545 P002.0932;09904 P002.0943;12671 P002.0933;09534 P002.0952;12545 P002.0934;09904 P002.0944;12671 P002.0935;12796 P002.0950;12960 P002.0936;13105 P002.0945;13319 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01848 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (4493829) 67108864, degreeTerms% "01848 1;01859 -1;04497 -1;06081 -1;06221 -2;08670 -2;09099 -1;12030 -1;12292 -1;12395 -1;12549 -2;12703 -2;12966 -1;13325 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01859 P002.0921;04497 P002.0922;06081 P002.0923;06221 P002.0924;08670 P002.0925;06221 P002.0926;08670 P002.0927;09099 P002.0928;12030 P002.0929;12292 P002.0930;12395 P002.0931;12549 P002.0953;12703 P002.0933;12549 P002.0954;12703 P002.0935;12966 P002.0936;13325 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01848 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1202027) 8388608, degreeTerms% "01848 1;01855 -1;04770 -1;06081 -1;07149 -2;08670 -2;11948 -1;12030 -1;07257 -1;12395 -1;09939 -2;12703 -2;13115 -1;13325 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01855 P002.0921;04770 P002.0938;06081 P002.0923;07149 P002.0939;08670 P002.0925;07149 P002.0940;08670 P002.0927;11948 P002.0941;12030 P002.0929;07257 P002.0942;12395 P002.0931;09939 P002.0943;12703 P002.0933;09939 P002.0944;12703 P002.0935;13115 P002.0945;13325 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01848 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (71567) 8388608, degreeTerms% "01848 1;01851 -1;05178 -1;06221 -1;07149 -1;08670 -1;08544 -1;09099 -1;11948 -1;12030 -1;09567 -1;12549 -1;09939 -1;12703 -1;12806 -1;12966 -1;13115 -1;13325 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01851 P002.0946;05178 P002.0947;06221 P002.0924;07149 P002.0939;08670 P002.0925;08544 P002.0948;09099 P002.0928;11948 P002.0941;12030 P002.0929;09567 P002.0949;12549 P002.0953;09939 P002.0943;12703 P002.0933;12806 P002.0950;12966 P002.0936;13115 P002.0945;13325 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01848 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (71567) 8388608, degreeTerms% "01848 1;01851 -1;05178 -1;06221 -1;07149 -1;08670 -1;08544 -1;09099 -1;11948 -1;12030 -1;09567 -1;12549 -1;09939 -1;12703 -1;12806 -1;12966 -1;13115 -1;13325 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01851 P002.0946;05178 P002.0947;06221 P002.0924;07149 P002.0939;08670 P002.0925;08544 P002.0948;09099 P002.0928;11948 P002.0941;12030 P002.0929;09567 P002.0949;12549 P002.0953;09939 P002.0943;12703 P002.0933;12806 P002.0950;12966 P002.0936;13115 P002.0945;13325 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01848 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4124773) 33554432, degreeTerms% "01848 1;01849 -1;05987 -1;12292 -1;07257 -1;12395 -1;09567 -2;12549 -2;09939 -2;12703 -2;12806 -1;12966 -1;13115 -1;13325 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01849 P002.0921;05987 P002.0951;12292 P002.0930;07257 P002.0942;12395 P002.0931;09567 P002.0949;12549 P002.0953;09939 P002.0943;12703 P002.0933;09567 P002.0952;12549 P002.0954;09939 P002.0944;12703 P002.0935;12806 P002.0950;12966 P002.0936;13115 P002.0945;13325 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00329 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-310227) 67108864, degreeTerms% "00329 1;00330 -1;01879 -1;02440 -1;02568 -1;02822 -1;02644 -1;02946 -1;03127 -1;03373 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00330 P001.0481;01879 P001.0537;02440 P001.0527;02568 P001.0573;02822 P001.0528;02644 P001.0536;02946 P001.0529;03127 P001.0534;03373 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00329 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-487107) 16777216, degreeTerms% "00329 1;00349 -1;00907 -1;02440 -1;01484 -1;02822 -1;01558 -1;02946 -1;02309 -1;03373 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00349 P001.0481;00907 P001.0523;01484 P001.0524;01558 P001.0525;02309 P001.0526;02440 P001.0527;02822 P001.0528;02946 P001.0529;03373 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00329 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-529029) 16777216, degreeTerms% "00329 1;00339 -1;01142 -1;02568 -1;01484 -1;02822 -1;02066 -1;03127 -1;02309 -1;03373 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00339 P001.0481;01142 P001.0572;01484 P001.0524;02066 P001.0532;02309 P001.0526;02568 P001.0573;02822 P001.0528;03127 P001.0534;03373 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00329 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2122719) 33554432, degreeTerms% "00329 1;00333 -1;01184 -1;02644 -1;01558 -1;02946 -1;02066 -1;03127 -1;02309 -1;03373 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00333 P001.0481;01184 P001.0535;01558 P001.0525;02066 P001.0532;02309 P001.0526;02644 P001.0536;02946 P001.0529;03127 P001.0534;03373 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00752
end
