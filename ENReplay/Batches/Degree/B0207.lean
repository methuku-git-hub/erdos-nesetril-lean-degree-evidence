module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13248
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015
public import ENReplay.Keys.P021
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P064
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows13248

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11243 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-251821) 67108864, degreeTerms% "11243 1;11248 -1;19758 -1;20718 -1;21292 -1;21441 -1;29263 -1;30139 -1;34094 -1;34514 -1;29268 -1;30144 -1;34101 -1;34518 -1;37567 -1;37749 -1;40652 -1;40756 -1;35288 -1;35531 -1;36276 -1;36511 -1;41582 -1;41725 -1;42497 -1;42662 -1;41586 -1;41727 -1;42501 -1;42664 -1;42951 -1;43016 -1;43191 -1;43267 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11248 B13248.0;19758 B13248.1;20718 B13248.2;21292 B13248.3;21441 B13248.4;29263 B13248.5;30139 B13248.6;34094 B13248.7;34514 B13248.8;29268 B13248.9;30144 B13248.10;34101 B13248.11;34518 B13248.12;37567 B13248.13;37749 B13248.14;40652 B13248.15;40756 B13248.16;35288 B13248.17;35531 B13248.18;36276 B13248.19;36511 B13248.20;41582 B13248.21;41725 B13248.22;42497 B13248.23;42662 B13248.24;41586 B13248.25;41727 B13248.26;42501 B13248.27;42664 B13248.28;42951 B13248.29;43016 B13248.30;43191 B13248.31;43267 B13248.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11243 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3625307) 67108864, degreeTerms% "11243 1;11247 -1;20830 -1;21216 -1;21292 -1;21441 -1;33217 -1;33730 -1;34094 -1;34514 -1;33224 -1;33737 -1;34101 -1;34518 -1;40405 -1;40500 -1;40652 -1;40756 -1;35699 -1;36203 -1;36276 -1;36511 -1;42089 -1;42268 -1;42497 -1;42662 -1;42130 -1;42272 -1;42501 -1;42664 -1;43067 -1;43126 -1;43191 -1;43267 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11247 B13248.0;20830 B13248.33;21216 B13248.34;21292 B13248.3;21441 B13248.4;33217 B13248.35;33730 B13248.36;34094 B13248.7;34514 B13248.8;33224 B13248.37;33737 B13248.38;34101 B13248.11;34518 B13248.12;40405 B13248.39;40500 B13248.40;40652 B13248.15;40756 B13248.16;35699 B13248.41;36203 B13248.42;36276 B13248.19;36511 B13248.20;42089 B13248.43;42268 B13248.44;42497 B13248.23;42662 B13248.24;42130 B13248.45;42272 B13248.46;42501 B13248.27;42664 B13248.28;43067 B13248.47;43126 B13248.48;43191 B13248.31;43267 B13248.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11243 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (740985) 67108864, degreeTerms% "11243 1;11246 -1;26125 -1;28016 -1;29263 -1;30139 -1;33217 -1;33730 -1;34094 -1;34514 -1;29924 -1;35751 -1;37567 -1;37749 -1;40405 -1;40500 -1;40652 -1;40756 -1;33529 -1;41156 -1;41582 -1;41725 -1;42089 -1;42268 -1;42497 -1;42662 -1;36394 -1;42367 -1;42951 -1;43016 -1;43067 -1;43126 -1;43191 -1;43267 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11246 B13248.0;26125 B13248.49;28016 B13248.50;29263 B13248.5;30139 B13248.6;33217 B13248.35;33730 B13248.36;34094 B13248.7;34514 B13248.8;29924 B13248.51;35751 B13248.52;37567 B13248.13;37749 B13248.14;40405 B13248.39;40500 B13248.40;40652 B13248.15;40756 B13248.16;33529 B13248.53;41156 B13248.54;41582 B13248.21;41725 B13248.22;42089 B13248.43;42268 B13248.44;42497 B13248.23;42662 B13248.24;36394 B13248.55;42367 B13248.56;42951 B13248.29;43016 B13248.30;43067 B13248.47;43126 B13248.48;43191 B13248.31;43267 B13248.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11243 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-635949) 33554432, degreeTerms% "11243 1;11245 -1;26158 -1;28030 -1;29268 -1;30144 -1;33224 -1;33737 -1;34101 -1;34518 -1;29924 -1;35751 -1;37567 -1;37749 -1;40405 -1;40500 -1;40652 -1;40756 -1;33578 -1;41184 -1;41586 -1;41727 -1;42130 -1;42272 -1;42501 -1;42664 -1;36394 -1;42367 -1;42951 -1;43016 -1;43067 -1;43126 -1;43191 -1;43267 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11245 B13248.0;26158 B13248.57;28030 B13248.58;29268 B13248.9;30144 B13248.10;33224 B13248.37;33737 B13248.38;34101 B13248.11;34518 B13248.12;29924 B13248.51;35751 B13248.52;37567 B13248.13;37749 B13248.14;40405 B13248.39;40500 B13248.40;40652 B13248.15;40756 B13248.16;33578 B13248.59;41184 B13248.60;41586 B13248.25;41727 B13248.26;42130 B13248.45;42272 B13248.46;42501 B13248.27;42664 B13248.28;36394 B13248.55;42367 B13248.56;42951 B13248.29;43016 B13248.30;43067 B13248.47;43126 B13248.48;43191 B13248.31;43267 B13248.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11243 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (97543) 67108864, degreeTerms% "11243 1;11244 -1;30510 -1;35083 -1;35288 -1;35531 -1;35699 -1;36203 -1;36276 -1;36511 -1;33529 -1;41156 -1;41582 -1;41725 -1;42089 -1;42268 -1;42497 -1;42662 -1;33578 -1;41184 -1;41586 -1;41727 -1;42130 -1;42272 -1;42501 -1;42664 -1;36394 -1;42367 -1;42951 -1;43016 -1;43067 -1;43126 -1;43191 -1;43267 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11244 B13248.0;30510 B13248.61;35083 B13248.62;35288 B13248.17;35531 B13248.18;35699 B13248.41;36203 B13248.42;36276 B13248.19;36511 B13248.20;33529 B13248.53;41156 B13248.54;41582 B13248.21;41725 B13248.22;42089 B13248.43;42268 B13248.44;42497 B13248.23;42662 B13248.24;33578 B13248.59;41184 B13248.60;41586 B13248.25;41727 B13248.26;42130 B13248.45;42272 B13248.46;42501 B13248.27;42664 B13248.28;36394 B13248.55;42367 B13248.56;42951 B13248.29;43016 B13248.30;43067 B13248.47;43126 B13248.48;43191 B13248.31;43267 B13248.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11250 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (764569) 67108864, degreeTerms% "11250 1;11255 -1;19292 -1;20719 -1;21217 -1;21442 -1;28020 -2;30141 -2;33732 -2;34516 -2;35753 -1;37750 -1;40501 -1;40757 -1;35084 -1;35532 -1;36204 -1;36512 -1;41165 -2;41726 -2;42269 -2;42663 -2;42368 -1;43017 -1;43127 -1;43268 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11255 B13248.0;19292 B13248.63;20719 B13248.2;21217 B13248.34;21442 B13248.4;28020 B13248.50;30141 B13248.6;33732 B13248.36;34516 B13248.8;28020 B13248.58;30141 B13248.10;33732 B13248.38;34516 B13248.12;35753 B13248.52;37750 B13248.14;40501 B13248.40;40757 B13248.16;35084 B13248.62;35532 B13248.18;36204 B13248.42;36512 B13248.20;41165 B13248.54;41726 B13248.22;42269 B13248.44;42663 B13248.24;41165 B13248.64;41726 B13248.26;42269 B13248.46;42663 B13248.28;42368 B13248.56;43017 B13248.30;43127 B13248.48;43268 B13248.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11250 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-109757) 4194304, degreeTerms% "11250 1;11254 -1;19759 -1;20719 -1;21293 -1;21442 -1;29265 -2;30141 -2;34096 -2;34516 -2;37569 -1;37750 -1;40653 -1;40757 -1;35289 -1;35532 -1;36277 -1;36512 -1;41583 -2;41726 -2;42498 -2;42663 -2;42952 -1;43017 -1;43192 -1;43268 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11254 B13248.0;19759 B13248.1;20719 B13248.2;21293 B13248.3;21442 B13248.4;29265 B13248.5;30141 B13248.6;34096 B13248.7;34516 B13248.8;29265 B13248.9;30141 B13248.10;34096 B13248.11;34516 B13248.12;37569 B13248.13;37750 B13248.14;40653 B13248.15;40757 B13248.16;35289 B13248.17;35532 B13248.18;36277 B13248.19;36512 B13248.20;41583 B13248.21;41726 B13248.22;42498 B13248.23;42663 B13248.24;41583 B13248.25;41726 B13248.26;42498 B13248.27;42663 B13248.28;42952 B13248.29;43017 B13248.30;43192 B13248.31;43268 B13248.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11250 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3860251) 67108864, degreeTerms% "11250 1;11253 -1;20831 -1;21217 -1;21293 -1;21442 -1;33219 -2;33732 -2;34096 -2;34516 -2;40406 -1;40501 -1;40653 -1;40757 -1;35700 -1;36204 -1;36277 -1;36512 -1;42096 -2;42269 -2;42498 -2;42663 -2;43070 -1;43127 -1;43192 -1;43268 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11253 B13248.0;20831 B13248.33;21217 B13248.34;21293 B13248.3;21442 B13248.4;33219 B13248.35;33732 B13248.36;34096 B13248.7;34516 B13248.8;33219 B13248.37;33732 B13248.38;34096 B13248.11;34516 B13248.12;40406 B13248.39;40501 B13248.40;40653 B13248.15;40757 B13248.16;35700 B13248.41;36204 B13248.42;36277 B13248.19;36512 B13248.20;42096 B13248.43;42269 B13248.44;42498 B13248.23;42663 B13248.24;42096 B13248.45;42269 B13248.46;42498 B13248.27;42663 B13248.28;43070 B13248.47;43127 B13248.48;43192 B13248.31;43268 B13248.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11250 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-310257) 33554432, degreeTerms% "11250 1;11252 -1;26131 -1;28020 -1;29265 -1;30141 -1;33219 -1;33732 -1;34096 -1;34516 -1;29926 -1;35753 -1;37569 -1;37750 -1;40406 -1;40501 -1;40653 -1;40757 -1;33536 -1;41165 -1;41583 -1;41726 -1;42096 -1;42269 -1;42498 -1;42663 -1;36396 -1;42368 -1;42952 -1;43017 -1;43070 -1;43127 -1;43192 -1;43268 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11252 B13248.65;26131 B13248.49;28020 B13248.50;29265 B13248.5;30141 B13248.6;33219 B13248.35;33732 B13248.36;34096 B13248.7;34516 B13248.8;29926 B13248.51;35753 B13248.52;37569 B13248.13;37750 B13248.14;40406 B13248.39;40501 B13248.40;40653 B13248.15;40757 B13248.16;33536 B13248.53;41165 B13248.54;41583 B13248.21;41726 B13248.22;42096 B13248.43;42269 B13248.44;42498 B13248.23;42663 B13248.24;36396 B13248.55;42368 B13248.56;42952 B13248.29;43017 B13248.30;43070 B13248.47;43127 B13248.48;43192 B13248.31;43268 B13248.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-310257) 33554432, degreeTerms% "11250 1;11252 -1;26131 -1;28020 -1;29265 -1;30141 -1;33219 -1;33732 -1;34096 -1;34516 -1;29926 -1;35753 -1;37569 -1;37750 -1;40406 -1;40501 -1;40653 -1;40757 -1;33536 -1;41165 -1;41583 -1;41726 -1;42096 -1;42269 -1;42498 -1;42663 -1;36396 -1;42368 -1;42952 -1;43017 -1;43070 -1;43127 -1;43192 -1;43268 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11250 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2184257) 67108864, degreeTerms% "11250 1;11251 -1;30512 -1;35084 -1;35289 -1;35532 -1;35700 -1;36204 -1;36277 -1;36512 -1;33536 -2;41165 -2;41583 -2;41726 -2;42096 -2;42269 -2;42498 -2;42663 -2;36396 -1;42368 -1;42952 -1;43017 -1;43070 -1;43127 -1;43192 -1;43268 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11251 B13248.0;30512 B13248.61;35084 B13248.62;35289 B13248.17;35532 B13248.18;35700 B13248.41;36204 B13248.42;36277 B13248.19;36512 B13248.20;33536 B13248.53;41165 B13248.54;41583 B13248.21;41726 B13248.22;42096 B13248.43;42269 B13248.44;42498 B13248.23;42663 B13248.24;33536 B13248.59;41165 B13248.64;41583 B13248.25;41726 B13248.26;42096 B13248.45;42269 B13248.46;42498 B13248.27;42663 B13248.28;36396 B13248.55;42368 B13248.56;42952 B13248.29;43017 B13248.30;43070 B13248.47;43127 B13248.48;43192 B13248.31;43268 B13248.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11256 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-952101) 33554432, degreeTerms% "11256 1;11261 -1;19293 -1;20720 -1;21229 -1;21443 -1;28031 -2;30145 -2;33740 -2;34521 -2;35835 -1;37751 -1;40504 -1;40758 -1;35087 -1;35535 -1;36216 -1;36515 -1;41461 -2;41728 -2;42274 -2;42665 -2;42872 -1;43018 -1;43204 -1;43322 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11261 B13248.66;19293 B13248.67;20720 B13248.68;21229 B13248.69;21443 B13248.70;28031 B13248.71;30145 B13248.72;33740 B13248.73;34521 B13248.74;28031 B13248.75;30145 B13248.76;33740 B13248.77;34521 B13248.78;35835 B13248.79;37751 B13248.80;40504 B13248.81;40758 B13248.82;35087 B13248.83;35535 B13248.84;36216 B13248.85;36515 B13248.86;41461 B13248.87;41728 B13248.88;42274 B13248.89;42665 B13248.90;41461 B13248.91;41728 B13248.92;42274 B13248.93;42665 B13248.94;42872 B13248.95;43018 B13248.96;43204 B13248.97;43322 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11256 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-418119) 16777216, degreeTerms% "11256 1;11260 -1;19760 -1;20720 -1;21300 -1;21443 -1;29269 -2;30145 -2;34104 -2;34521 -2;37571 -1;37751 -1;40656 -1;40758 -1;35292 -1;35535 -1;36282 -1;36515 -1;41588 -2;41728 -2;42503 -2;42665 -2;42953 -1;43018 -1;43269 -1;43322 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11260 B13248.66;19760 B13248.99;20720 B13248.68;21300 B13248.100;21443 B13248.70;29269 B13248.101;30145 B13248.72;34104 B13248.102;34521 B13248.74;29269 B13248.103;30145 B13248.76;34104 B13248.104;34521 B13248.78;37571 B13248.105;37751 B13248.80;40656 B13248.106;40758 B13248.82;35292 B13248.107;35535 B13248.84;36282 B13248.108;36515 B13248.86;41588 B13248.109;41728 B13248.88;42503 B13248.110;42665 B13248.90;41588 B13248.111;41728 B13248.92;42503 B13248.112;42665 B13248.94;42953 B13248.113;43018 B13248.96;43269 B13248.114;43322 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11256 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1985433) 67108864, degreeTerms% "11256 1;11259 -1;20977 -1;21229 -1;21300 -1;21443 -1;33227 -2;33740 -2;34104 -2;34521 -2;40411 -1;40504 -1;40656 -1;40758 -1;35936 -1;36216 -1;36282 -1;36515 -1;42132 -2;42274 -2;42503 -2;42665 -2;43128 -1;43204 -1;43269 -1;43322 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11259 B13248.66;20977 B13248.115;21229 B13248.69;21300 B13248.100;21443 B13248.70;33227 B13248.116;33740 B13248.73;34104 B13248.102;34521 B13248.74;33227 B13248.117;33740 B13248.77;34104 B13248.104;34521 B13248.78;40411 B13248.118;40504 B13248.81;40656 B13248.106;40758 B13248.82;35936 B13248.119;36216 B13248.85;36282 B13248.108;36515 B13248.86;42132 B13248.120;42274 B13248.89;42503 B13248.110;42665 B13248.90;42132 B13248.121;42274 B13248.93;42503 B13248.112;42665 B13248.94;43128 B13248.122;43204 B13248.97;43269 B13248.114;43322 B13248.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11256 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1324755) 67108864, degreeTerms% "11256 1;11258 -1;26690 -1;28031 -1;29269 -1;30145 -1;33227 -1;33740 -1;34104 -1;34521 -1;33867 -1;35835 -1;37571 -1;37751 -1;40411 -1;40504 -1;40656 -1;40758 -1;39335 -1;41461 -1;41588 -1;41728 -1;42132 -1;42274 -1;42503 -1;42665 -1;42379 -1;42872 -1;42953 -1;43018 -1;43128 -1;43204 -1;43269 -1;43322 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11258 B13248.123;26690 B13248.124;28031 B13248.71;29269 B13248.101;30145 B13248.72;33227 B13248.116;33740 B13248.73;34104 B13248.102;34521 B13248.74;33867 B13248.125;35835 B13248.79;37571 B13248.105;37751 B13248.80;40411 B13248.118;40504 B13248.81;40656 B13248.106;40758 B13248.82;39335 B13248.126;41461 B13248.87;41588 B13248.109;41728 B13248.88;42132 B13248.120;42274 B13248.89;42503 B13248.110;42665 B13248.90;42379 B13248.127;42872 B13248.95;42953 B13248.113;43018 B13248.96;43128 B13248.122;43204 B13248.97;43269 B13248.114;43322 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1324755) 67108864, degreeTerms% "11256 1;11258 -1;26690 -1;28031 -1;29269 -1;30145 -1;33227 -1;33740 -1;34104 -1;34521 -1;33867 -1;35835 -1;37571 -1;37751 -1;40411 -1;40504 -1;40656 -1;40758 -1;39335 -1;41461 -1;41588 -1;41728 -1;42132 -1;42274 -1;42503 -1;42665 -1;42379 -1;42872 -1;42953 -1;43018 -1;43128 -1;43204 -1;43269 -1;43322 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13248
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13264

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11256 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2055183) 67108864, degreeTerms% "11256 1;11257 -1;34863 -1;35087 -1;35292 -1;35535 -1;35936 -1;36216 -1;36282 -1;36515 -1;39335 -2;41461 -2;41588 -2;41728 -2;42132 -2;42274 -2;42503 -2;42665 -2;42379 -1;42872 -1;42953 -1;43018 -1;43128 -1;43204 -1;43269 -1;43322 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11257 B13248.66;34863 B13248.128;35087 B13248.83;35292 B13248.107;35535 B13248.84;35936 B13248.119;36216 B13248.85;36282 B13248.108;36515 B13248.86;39335 B13248.126;41461 B13248.87;41588 B13248.109;41728 B13248.88;42132 B13248.120;42274 B13248.89;42503 B13248.110;42665 B13248.90;39335 B13248.129;41461 B13248.91;41588 B13248.111;41728 B13248.92;42132 B13248.121;42274 B13248.93;42503 B13248.112;42665 B13248.94;42379 B13248.127;42872 B13248.95;42953 B13248.113;43018 B13248.96;43128 B13248.122;43204 B13248.97;43269 B13248.114;43322 B13248.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11262 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-863775) 67108864, degreeTerms% "11262 1;11267 -1;19294 -1;20721 -1;21230 -1;21444 -1;28033 -2;30147 -2;33741 -2;34522 -2;35837 -1;37754 -1;40505 -1;40760 -1;35088 -1;35536 -1;36217 -1;36516 -1;41462 -2;41730 -2;42275 -2;42667 -2;42874 -1;43020 -1;43205 -1;43323 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11267 B13248.66;19294 B13248.67;20721 B13248.68;21230 B13248.69;21444 B13248.70;28033 B13248.71;30147 B13248.72;33741 B13248.73;34522 B13248.74;28033 B13248.75;30147 B13248.76;33741 B13248.77;34522 B13248.78;35837 B13248.79;37754 B13248.80;40505 B13248.81;40760 B13248.82;35088 B13248.83;35536 B13248.84;36217 B13248.85;36516 B13248.86;41462 B13248.130;41730 B13248.88;42275 B13248.89;42667 B13248.90;41462 B13248.131;41730 B13248.92;42275 B13248.93;42667 B13248.94;42874 B13248.95;43020 B13248.96;43205 B13248.97;43323 B13248.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11262 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-560931) 33554432, degreeTerms% "11262 1;11266 -1;19764 -1;20721 -1;21304 -1;21444 -1;29275 -2;30147 -2;34109 -2;34522 -2;37573 -1;37754 -1;40657 -1;40760 -1;35296 -1;35536 -1;36286 -1;36516 -1;41589 -2;41730 -2;42504 -2;42667 -2;42954 -1;43020 -1;43270 -1;43323 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11266 B13248.66;19764 B13248.99;20721 B13248.68;21304 B13248.100;21444 B13248.70;29275 B13248.101;30147 B13248.72;34109 B13248.102;34522 B13248.74;29275 B13248.103;30147 B13248.76;34109 B13248.104;34522 B13248.78;37573 B13248.105;37754 B13248.80;40657 B13248.106;40760 B13248.82;35296 B13248.107;35536 B13248.84;36286 B13248.108;36516 B13248.86;41589 B13248.109;41730 B13248.88;42504 B13248.110;42667 B13248.90;41589 B13248.111;41730 B13248.92;42504 B13248.112;42667 B13248.94;42954 B13248.113;43020 B13248.96;43270 B13248.114;43323 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11262 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-229497) 16777216, degreeTerms% "11262 1;11265 -1;20956 -1;21230 -1;21304 -1;21444 -1;33228 -2;33741 -2;34109 -2;34522 -2;40412 -1;40505 -1;40657 -1;40760 -1;35912 -1;36217 -1;36286 -1;36516 -1;42133 -2;42275 -2;42504 -2;42667 -2;43129 -1;43205 -1;43270 -1;43323 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11265 B13248.66;20956 B13248.115;21230 B13248.69;21304 B13248.100;21444 B13248.70;33228 B13248.116;33741 B13248.73;34109 B13248.102;34522 B13248.74;33228 B13248.117;33741 B13248.77;34109 B13248.104;34522 B13248.78;40412 B13248.118;40505 B13248.81;40657 B13248.106;40760 B13248.82;35912 B13248.119;36217 B13248.85;36286 B13248.108;36516 B13248.86;42133 B13248.120;42275 B13248.89;42504 B13248.110;42667 B13248.90;42133 B13248.121;42275 B13248.93;42504 B13248.112;42667 B13248.94;43129 B13248.122;43205 B13248.97;43270 B13248.114;43323 B13248.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11262 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-128467) 8388608, degreeTerms% "11262 1;11264 -1;26692 -1;28033 -1;29275 -1;30147 -1;33228 -1;33741 -1;34109 -1;34522 -1;33869 -1;35837 -1;37573 -1;37754 -1;40412 -1;40505 -1;40657 -1;40760 -1;39336 -1;41462 -1;41589 -1;41730 -1;42133 -1;42275 -1;42504 -1;42667 -1;42380 -1;42874 -1;42954 -1;43020 -1;43129 -1;43205 -1;43270 -1;43323 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11264 B13248.123;26692 B13248.124;28033 B13248.71;29275 B13248.101;30147 B13248.72;33228 B13248.116;33741 B13248.73;34109 B13248.102;34522 B13248.74;33869 B13248.125;35837 B13248.79;37573 B13248.105;37754 B13248.80;40412 B13248.118;40505 B13248.81;40657 B13248.106;40760 B13248.82;39336 B13248.126;41462 B13248.130;41589 B13248.109;41730 B13248.88;42133 B13248.120;42275 B13248.89;42504 B13248.110;42667 B13248.90;42380 B13248.127;42874 B13248.95;42954 B13248.113;43020 B13248.96;43129 B13248.122;43205 B13248.97;43270 B13248.114;43323 B13248.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-128467) 8388608, degreeTerms% "11262 1;11264 -1;26692 -1;28033 -1;29275 -1;30147 -1;33228 -1;33741 -1;34109 -1;34522 -1;33869 -1;35837 -1;37573 -1;37754 -1;40412 -1;40505 -1;40657 -1;40760 -1;39336 -1;41462 -1;41589 -1;41730 -1;42133 -1;42275 -1;42504 -1;42667 -1;42380 -1;42874 -1;42954 -1;43020 -1;43129 -1;43205 -1;43270 -1;43323 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11262 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-157627) 8388608, degreeTerms% "11262 1;11263 -1;34864 -1;35088 -1;35296 -1;35536 -1;35912 -1;36217 -1;36286 -1;36516 -1;39336 -2;41462 -2;41589 -2;41730 -2;42133 -2;42275 -2;42504 -2;42667 -2;42380 -1;42874 -1;42954 -1;43020 -1;43129 -1;43205 -1;43270 -1;43323 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11263 B13248.66;34864 B13248.128;35088 B13248.83;35296 B13248.107;35536 B13248.84;35912 B13248.119;36217 B13248.85;36286 B13248.108;36516 B13248.86;39336 B13248.126;41462 B13248.130;41589 B13248.109;41730 B13248.88;42133 B13248.120;42275 B13248.89;42504 B13248.110;42667 B13248.90;39336 B13248.129;41462 B13248.131;41589 B13248.111;41730 B13248.92;42133 B13248.121;42275 B13248.93;42504 B13248.112;42667 B13248.94;42380 B13248.127;42874 B13248.95;42954 B13248.113;43020 B13248.96;43129 B13248.122;43205 B13248.97;43270 B13248.114;43323 B13248.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11268 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1047625) 67108864, degreeTerms% "11268 1;11274 -1;19295 -1;20722 -1;21231 -1;21445 -1;28032 -1;30146 -1;33742 -1;34523 -1;28034 -1;30148 -1;33744 -1;34524 -1;35827 -1;37752 -1;40506 -1;40761 -1;35091 -1;35538 -1;36220 -1;36519 -1;41463 -1;41731 -1;42276 -1;42668 -1;41464 -1;41732 -1;42277 -1;42669 -1;42875 -1;43021 -1;43206 -1;43324 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11274 B13248.66;19295 B13248.67;20722 B13248.68;21231 B13248.69;21445 B13248.70;28032 B13248.71;30146 B13248.72;33742 B13248.73;34523 B13248.74;28034 B13248.75;30148 B13248.76;33744 B13248.77;34524 B13248.78;35827 B13248.79;37752 B13248.80;40506 B13248.81;40761 B13248.82;35091 B13248.83;35538 B13248.84;36220 B13248.85;36519 B13248.86;41463 B13248.87;41731 B13248.88;42276 B13248.89;42668 B13248.90;41464 B13248.91;41732 B13248.92;42277 B13248.132;42669 B13248.94;42875 B13248.133;43021 B13248.96;43206 B13248.97;43324 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11268 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-443261) 33554432, degreeTerms% "11268 1;11273 -1;19765 -1;20722 -1;21305 -1;21445 -1;29274 -1;30146 -1;34110 -1;34523 -1;29276 -1;30148 -1;34111 -1;34524 -1;37572 -1;37752 -1;40658 -1;40761 -1;35298 -1;35538 -1;36288 -1;36519 -1;41590 -1;41731 -1;42505 -1;42668 -1;41591 -1;41732 -1;42506 -1;42669 -1;42955 -1;43021 -1;43271 -1;43324 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11273 B13248.66;19765 B13248.99;20722 B13248.68;21305 B13248.100;21445 B13248.70;29274 B13248.101;30146 B13248.72;34110 B13248.102;34523 B13248.74;29276 B13248.103;30148 B13248.76;34111 B13248.104;34524 B13248.78;37572 B13248.105;37752 B13248.80;40658 B13248.106;40761 B13248.82;35298 B13248.107;35538 B13248.84;36288 B13248.108;36519 B13248.86;41590 B13248.109;41731 B13248.88;42505 B13248.110;42668 B13248.90;41591 B13248.111;41732 B13248.92;42506 B13248.112;42669 B13248.94;42955 B13248.113;43021 B13248.96;43271 B13248.114;43324 B13248.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11268 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1692693) 67108864, degreeTerms% "11268 1;11272 -1;20978 -1;21231 -1;21305 -1;21445 -1;33229 -1;33742 -1;34110 -1;34523 -1;33230 -1;33744 -1;34111 -1;34524 -1;40413 -1;40506 -1;40658 -1;40761 -1;35938 -1;36220 -1;36288 -1;36519 -1;42134 -1;42276 -1;42505 -1;42668 -1;42136 -1;42277 -1;42506 -1;42669 -1;43130 -1;43206 -1;43271 -1;43324 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11272 B13248.66;20978 B13248.115;21231 B13248.69;21305 B13248.100;21445 B13248.70;33229 B13248.116;33742 B13248.73;34110 B13248.102;34523 B13248.74;33230 B13248.117;33744 B13248.77;34111 B13248.104;34524 B13248.78;40413 B13248.118;40506 B13248.81;40658 B13248.106;40761 B13248.82;35938 B13248.119;36220 B13248.85;36288 B13248.108;36519 B13248.86;42134 B13248.120;42276 B13248.89;42505 B13248.110;42668 B13248.90;42136 B13248.121;42277 B13248.132;42506 B13248.112;42669 B13248.94;43130 B13248.122;43206 B13248.97;43271 B13248.114;43324 B13248.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11268 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1266853) 67108864, degreeTerms% "11268 1;11271 -1;26656 -1;28032 -1;29274 -1;30146 -1;33229 -1;33742 -1;34110 -1;34523 -1;33839 -1;35827 -1;37572 -1;37752 -1;40413 -1;40506 -1;40658 -1;40761 -1;39275 -1;41463 -1;41590 -1;41731 -1;42134 -1;42276 -1;42505 -1;42668 -1;42343 -1;42875 -1;42955 -1;43021 -1;43130 -1;43206 -1;43271 -1;43324 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11271 B13248.66;26656 B13248.124;28032 B13248.71;29274 B13248.101;30146 B13248.72;33229 B13248.116;33742 B13248.73;34110 B13248.102;34523 B13248.74;33839 B13248.125;35827 B13248.79;37572 B13248.105;37752 B13248.80;40413 B13248.118;40506 B13248.81;40658 B13248.106;40761 B13248.82;39275 B13248.126;41463 B13248.87;41590 B13248.109;41731 B13248.88;42134 B13248.120;42276 B13248.89;42505 B13248.110;42668 B13248.90;42343 B13248.127;42875 B13248.133;42955 B13248.113;43021 B13248.96;43130 B13248.122;43206 B13248.97;43271 B13248.114;43324 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11268 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1038437) 67108864, degreeTerms% "11268 1;11270 -1;26691 -1;28034 -1;29276 -1;30148 -1;33230 -1;33744 -1;34111 -1;34524 -1;33839 -1;35827 -1;37572 -1;37752 -1;40413 -1;40506 -1;40658 -1;40761 -1;39331 -1;41464 -1;41591 -1;41732 -1;42136 -1;42277 -1;42506 -1;42669 -1;42343 -1;42875 -1;42955 -1;43021 -1;43130 -1;43206 -1;43271 -1;43324 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11270 B13248.66;26691 B13248.134;28034 B13248.75;29276 B13248.103;30148 B13248.76;33230 B13248.117;33744 B13248.77;34111 B13248.104;34524 B13248.78;33839 B13248.125;35827 B13248.79;37572 B13248.105;37752 B13248.80;40413 B13248.118;40506 B13248.81;40658 B13248.106;40761 B13248.82;39331 B13248.129;41464 B13248.91;41591 B13248.111;41732 B13248.92;42136 B13248.121;42277 B13248.132;42506 B13248.112;42669 B13248.94;42343 B13248.127;42875 B13248.133;42955 B13248.113;43021 B13248.96;43130 B13248.122;43206 B13248.97;43271 B13248.114;43324 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11268 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-470725) 33554432, degreeTerms% "11268 1;11269 -1;34866 -1;35091 -1;35298 -1;35538 -1;35938 -1;36220 -1;36288 -1;36519 -1;39275 -1;41463 -1;41590 -1;41731 -1;42134 -1;42276 -1;42505 -1;42668 -1;39331 -1;41464 -1;41591 -1;41732 -1;42136 -1;42277 -1;42506 -1;42669 -1;42343 -1;42875 -1;42955 -1;43021 -1;43130 -1;43206 -1;43271 -1;43324 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11269 B13248.66;34866 B13248.128;35091 B13248.83;35298 B13248.107;35538 B13248.84;35938 B13248.119;36220 B13248.85;36288 B13248.108;36519 B13248.86;39275 B13248.126;41463 B13248.87;41590 B13248.109;41731 B13248.88;42134 B13248.120;42276 B13248.89;42505 B13248.110;42668 B13248.90;39331 B13248.129;41464 B13248.91;41591 B13248.111;41732 B13248.92;42136 B13248.121;42277 B13248.132;42506 B13248.112;42669 B13248.94;42343 B13248.127;42875 B13248.133;42955 B13248.113;43021 B13248.96;43130 B13248.122;43206 B13248.97;43271 B13248.114;43324 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11275 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-445629) 67108864, degreeTerms% "11275 1;11280 -1;19296 -1;20723 -1;21233 -1;21446 -1;28036 -2;30150 -2;33745 -2;34525 -2;35836 -1;37755 -1;40507 -1;40762 -1;35089 -1;35537 -1;36219 -1;36518 -1;41464 -2;41733 -2;42277 -2;42670 -2;42876 -1;43022 -1;43207 -1;43325 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11280 B13248.66;19296 B13248.67;20723 B13248.68;21233 B13248.69;21446 B13248.70;28036 B13248.71;30150 B13248.72;33745 B13248.73;34525 B13248.74;28036 B13248.75;30150 B13248.76;33745 B13248.77;34525 B13248.78;35836 B13248.79;37755 B13248.80;40507 B13248.81;40762 B13248.82;35089 B13248.83;35537 B13248.84;36219 B13248.85;36518 B13248.86;41464 B13248.130;41733 B13248.88;42277 B13248.89;42670 B13248.90;41464 B13248.131;41733 B13248.92;42277 B13248.93;42670 B13248.94;42876 B13248.95;43022 B13248.96;43207 B13248.97;43325 B13248.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11275 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (128675) 67108864, degreeTerms% "11275 1;11279 -1;19766 -1;20723 -1;21306 -1;21446 -1;29277 -2;30150 -2;34112 -2;34525 -2;37574 -1;37755 -1;40659 -1;40762 -1;35297 -1;35537 -1;36287 -1;36518 -1;41592 -2;41733 -2;42507 -2;42670 -2;42956 -1;43022 -1;43272 -1;43325 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11279 B13248.66;19766 B13248.99;20723 B13248.68;21306 B13248.100;21446 B13248.70;29277 B13248.101;30150 B13248.72;34112 B13248.102;34525 B13248.74;29277 B13248.103;30150 B13248.76;34112 B13248.104;34525 B13248.78;37574 B13248.105;37755 B13248.80;40659 B13248.106;40762 B13248.82;35297 B13248.107;35537 B13248.84;36287 B13248.108;36518 B13248.86;41592 B13248.109;41733 B13248.88;42507 B13248.110;42670 B13248.90;41592 B13248.111;41733 B13248.92;42507 B13248.112;42670 B13248.94;42956 B13248.113;43022 B13248.96;43272 B13248.114;43325 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11275 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-724659) 67108864, degreeTerms% "11275 1;11278 -1;20979 -1;21233 -1;21306 -1;21446 -1;33231 -2;33745 -2;34112 -2;34525 -2;40414 -1;40507 -1;40659 -1;40762 -1;35937 -1;36219 -1;36287 -1;36518 -1;42135 -2;42277 -2;42507 -2;42670 -2;43131 -1;43207 -1;43272 -1;43325 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11278 B13248.66;20979 B13248.115;21233 B13248.69;21306 B13248.100;21446 B13248.70;33231 B13248.116;33745 B13248.73;34112 B13248.102;34525 B13248.74;33231 B13248.117;33745 B13248.77;34112 B13248.104;34525 B13248.78;40414 B13248.118;40507 B13248.81;40659 B13248.106;40762 B13248.82;35937 B13248.119;36219 B13248.85;36287 B13248.108;36518 B13248.86;42135 B13248.120;42277 B13248.89;42507 B13248.110;42670 B13248.90;42135 B13248.121;42277 B13248.93;42507 B13248.112;42670 B13248.94;43131 B13248.122;43207 B13248.97;43272 B13248.114;43325 B13248.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13264
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13280

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11275 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-768679) 67108864, degreeTerms% "11275 1;11277 -1;26693 -1;28036 -1;29277 -1;30150 -1;33231 -1;33745 -1;34112 -1;34525 -1;33868 -1;35836 -1;37574 -1;37755 -1;40414 -1;40507 -1;40659 -1;40762 -1;39313 -1;41464 -1;41592 -1;41733 -1;42135 -1;42277 -1;42507 -1;42670 -1;42375 -1;42876 -1;42956 -1;43022 -1;43131 -1;43207 -1;43272 -1;43325 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11277 B13248.123;26693 B13248.124;28036 B13248.71;29277 B13248.101;30150 B13248.72;33231 B13248.116;33745 B13248.73;34112 B13248.102;34525 B13248.74;33868 B13248.125;35836 B13248.79;37574 B13248.105;37755 B13248.80;40414 B13248.118;40507 B13248.81;40659 B13248.106;40762 B13248.82;39313 B13248.126;41464 B13248.130;41592 B13248.109;41733 B13248.88;42135 B13248.120;42277 B13248.89;42507 B13248.110;42670 B13248.90;42375 B13248.127;42876 B13248.95;42956 B13248.113;43022 B13248.96;43131 B13248.122;43207 B13248.97;43272 B13248.114;43325 B13248.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-768679) 67108864, degreeTerms% "11275 1;11277 -1;26693 -1;28036 -1;29277 -1;30150 -1;33231 -1;33745 -1;34112 -1;34525 -1;33868 -1;35836 -1;37574 -1;37755 -1;40414 -1;40507 -1;40659 -1;40762 -1;39313 -1;41464 -1;41592 -1;41733 -1;42135 -1;42277 -1;42507 -1;42670 -1;42375 -1;42876 -1;42956 -1;43022 -1;43131 -1;43207 -1;43272 -1;43325 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11275 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1041089) 67108864, degreeTerms% "11275 1;11276 -1;34865 -1;35089 -1;35297 -1;35537 -1;35937 -1;36219 -1;36287 -1;36518 -1;39313 -2;41464 -2;41592 -2;41733 -2;42135 -2;42277 -2;42507 -2;42670 -2;42375 -1;42876 -1;42956 -1;43022 -1;43131 -1;43207 -1;43272 -1;43325 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11276 B13248.66;34865 B13248.128;35089 B13248.83;35297 B13248.107;35537 B13248.84;35937 B13248.119;36219 B13248.85;36287 B13248.108;36518 B13248.86;39313 B13248.126;41464 B13248.130;41592 B13248.109;41733 B13248.88;42135 B13248.120;42277 B13248.89;42507 B13248.110;42670 B13248.90;39313 B13248.129;41464 B13248.131;41592 B13248.111;41733 B13248.92;42135 B13248.121;42277 B13248.93;42507 B13248.112;42670 B13248.94;42375 B13248.127;42876 B13248.95;42956 B13248.113;43022 B13248.96;43131 B13248.122;43207 B13248.97;43272 B13248.114;43325 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11281 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-312781) 16777216, degreeTerms% "11281 1;11287 -1;19298 -1;20724 -1;21234 -1;21447 -1;28037 -1;30151 -1;33746 -1;34526 -1;28038 -1;30152 -1;33747 -1;34527 -1;35838 -1;37756 -1;40508 -1;40764 -1;35093 -1;35540 -1;36222 -1;36522 -1;41465 -1;41735 -1;42278 -1;42672 -1;41466 -1;41736 -1;42279 -1;42673 -1;42877 -1;43024 -1;43211 -1;43330 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11287 B13248.66;19298 B13248.67;20724 B13248.68;21234 B13248.69;21447 B13248.70;28037 B13248.71;30151 B13248.72;33746 B13248.73;34526 B13248.74;28038 B13248.75;30152 B13248.76;33747 B13248.77;34527 B13248.78;35838 B13248.79;37756 B13248.80;40508 B13248.81;40764 B13248.82;35093 B13248.83;35540 B13248.84;36222 B13248.85;36522 B13248.86;41465 B13248.87;41735 B13248.88;42278 B13248.89;42672 B13248.90;41466 B13248.91;41736 B13248.92;42279 B13248.132;42673 B13248.94;42877 B13248.95;43024 B13248.96;43211 B13248.97;43330 B13248.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11281 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-148575) 16777216, degreeTerms% "11281 1;11286 -1;19761 -1;20724 -1;21301 -1;21447 -1;29270 -1;30151 -1;34105 -1;34526 -1;29271 -1;30152 -1;34107 -1;34527 -1;37572 -1;37756 -1;40658 -1;40764 -1;35295 -1;35540 -1;36285 -1;36522 -1;41590 -1;41735 -1;42505 -1;42672 -1;41592 -1;41736 -1;42507 -1;42673 -1;42958 -1;43024 -1;43277 -1;43330 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11286 B13248.66;19761 B13248.99;20724 B13248.68;21301 B13248.100;21447 B13248.70;29270 B13248.101;30151 B13248.72;34105 B13248.102;34526 B13248.74;29271 B13248.103;30152 B13248.76;34107 B13248.104;34527 B13248.78;37572 B13248.135;37756 B13248.80;40658 B13248.136;40764 B13248.82;35295 B13248.107;35540 B13248.84;36285 B13248.108;36522 B13248.86;41590 B13248.137;41735 B13248.88;42505 B13248.138;42672 B13248.90;41592 B13248.139;41736 B13248.92;42507 B13248.140;42673 B13248.94;42958 B13248.113;43024 B13248.96;43277 B13248.114;43330 B13248.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11281 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-579595) 67108864, degreeTerms% "11281 1;11285 -1;20980 -1;21234 -1;21301 -1;21447 -1;33232 -1;33746 -1;34105 -1;34526 -1;33233 -1;33747 -1;34107 -1;34527 -1;40415 -1;40508 -1;40658 -1;40764 -1;35940 -1;36222 -1;36285 -1;36522 -1;42137 -1;42278 -1;42505 -1;42672 -1;42139 -1;42279 -1;42507 -1;42673 -1;43135 -1;43211 -1;43277 -1;43330 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11285 B13248.66;20980 B13248.115;21234 B13248.69;21301 B13248.100;21447 B13248.70;33232 B13248.116;33746 B13248.73;34105 B13248.102;34526 B13248.74;33233 B13248.117;33747 B13248.77;34107 B13248.104;34527 B13248.78;40415 B13248.118;40508 B13248.81;40658 B13248.136;40764 B13248.82;35940 B13248.119;36222 B13248.85;36285 B13248.108;36522 B13248.86;42137 B13248.120;42278 B13248.89;42505 B13248.138;42672 B13248.90;42139 B13248.121;42279 B13248.132;42507 B13248.140;42673 B13248.94;43135 B13248.122;43211 B13248.97;43277 B13248.114;43330 B13248.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11281 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-895589) 67108864, degreeTerms% "11281 1;11284 -1;26666 -1;28037 -1;29270 -1;30151 -1;33232 -1;33746 -1;34105 -1;34526 -1;33849 -1;35838 -1;37572 -1;37756 -1;40415 -1;40508 -1;40658 -1;40764 -1;39286 -1;41465 -1;41590 -1;41735 -1;42137 -1;42278 -1;42505 -1;42672 -1;42354 -1;42877 -1;42958 -1;43024 -1;43135 -1;43211 -1;43277 -1;43330 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11284 B13248.66;26666 B13248.124;28037 B13248.71;29270 B13248.101;30151 B13248.72;33232 B13248.116;33746 B13248.73;34105 B13248.102;34526 B13248.74;33849 B13248.125;35838 B13248.79;37572 B13248.135;37756 B13248.80;40415 B13248.118;40508 B13248.81;40658 B13248.136;40764 B13248.82;39286 B13248.126;41465 B13248.87;41590 B13248.137;41735 B13248.88;42137 B13248.120;42278 B13248.89;42505 B13248.138;42672 B13248.90;42354 B13248.127;42877 B13248.95;42958 B13248.113;43024 B13248.96;43135 B13248.122;43211 B13248.97;43277 B13248.114;43330 B13248.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11281 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1434069) 67108864, degreeTerms% "11281 1;11283 -1;26694 -1;28038 -1;29271 -1;30152 -1;33233 -1;33747 -1;34107 -1;34527 -1;33849 -1;35838 -1;37572 -1;37756 -1;40415 -1;40508 -1;40658 -1;40764 -1;39337 -1;41466 -1;41592 -1;41736 -1;42139 -1;42279 -1;42507 -1;42673 -1;42354 -1;42877 -1;42958 -1;43024 -1;43135 -1;43211 -1;43277 -1;43330 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11283 B13248.66;26694 B13248.134;28038 B13248.75;29271 B13248.103;30152 B13248.76;33233 B13248.117;33747 B13248.77;34107 B13248.104;34527 B13248.78;33849 B13248.125;35838 B13248.79;37572 B13248.135;37756 B13248.80;40415 B13248.118;40508 B13248.81;40658 B13248.136;40764 B13248.82;39337 B13248.129;41466 B13248.91;41592 B13248.139;41736 B13248.92;42139 B13248.121;42279 B13248.132;42507 B13248.140;42673 B13248.94;42354 B13248.127;42877 B13248.95;42958 B13248.113;43024 B13248.96;43135 B13248.122;43211 B13248.97;43277 B13248.114;43330 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11281 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-112101) 8388608, degreeTerms% "11281 1;11282 -1;34868 -1;35093 -1;35295 -1;35540 -1;35940 -1;36222 -1;36285 -1;36522 -1;39286 -1;41465 -1;41590 -1;41735 -1;42137 -1;42278 -1;42505 -1;42672 -1;39337 -1;41466 -1;41592 -1;41736 -1;42139 -1;42279 -1;42507 -1;42673 -1;42354 -1;42877 -1;42958 -1;43024 -1;43135 -1;43211 -1;43277 -1;43330 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11282 B13248.66;34868 B13248.128;35093 B13248.83;35295 B13248.107;35540 B13248.84;35940 B13248.119;36222 B13248.85;36285 B13248.108;36522 B13248.86;39286 B13248.126;41465 B13248.87;41590 B13248.137;41735 B13248.88;42137 B13248.120;42278 B13248.89;42505 B13248.138;42672 B13248.90;39337 B13248.129;41466 B13248.91;41592 B13248.139;41736 B13248.92;42139 B13248.121;42279 B13248.132;42507 B13248.140;42673 B13248.94;42354 B13248.127;42877 B13248.95;42958 B13248.113;43024 B13248.96;43135 B13248.122;43211 B13248.97;43277 B13248.114;43330 B13248.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11288 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-14927) 16777216, degreeTerms% "11288 1;11293 -1;19299 -1;20725 -1;21235 -1;21448 -1;28039 -2;30154 -2;33748 -2;34528 -2;35840 -1;37758 -1;40509 -1;40765 -1;35092 -1;35539 -1;36221 -1;36521 -1;41466 -2;41737 -2;42279 -2;42674 -2;42878 -1;43025 -1;43212 -1;43331 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11293 B13248.66;19299 B13248.67;20725 B13248.68;21235 B13248.69;21448 B13248.70;28039 B13248.71;30154 B13248.72;33748 B13248.73;34528 B13248.74;28039 B13248.75;30154 B13248.76;33748 B13248.77;34528 B13248.78;35840 B13248.79;37758 B13248.80;40509 B13248.81;40765 B13248.82;35092 B13248.83;35539 B13248.84;36221 B13248.85;36521 B13248.86;41466 B13248.130;41737 B13248.88;42279 B13248.89;42674 B13248.90;41466 B13248.131;41737 B13248.92;42279 B13248.93;42674 B13248.94;42878 B13248.95;43025 B13248.96;43212 B13248.97;43331 B13248.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11288 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-767917) 67108864, degreeTerms% "11288 1;11292 -1;19762 -1;20725 -1;21303 -1;21448 -1;29273 -2;30154 -2;34108 -2;34528 -2;37574 -1;37758 -1;40659 -1;40765 -1;35293 -1;35539 -1;36284 -1;36521 -1;41591 -2;41737 -2;42506 -2;42674 -2;42959 -1;43025 -1;43278 -1;43331 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11292 B13248.66;19762 B13248.99;20725 B13248.68;21303 B13248.100;21448 B13248.70;29273 B13248.101;30154 B13248.72;34108 B13248.102;34528 B13248.74;29273 B13248.103;30154 B13248.76;34108 B13248.104;34528 B13248.78;37574 B13248.135;37758 B13248.80;40659 B13248.136;40765 B13248.82;35293 B13248.107;35539 B13248.84;36284 B13248.108;36521 B13248.86;41591 B13248.137;41737 B13248.88;42506 B13248.138;42674 B13248.90;41591 B13248.139;41737 B13248.92;42506 B13248.140;42674 B13248.94;42959 B13248.113;43025 B13248.96;43278 B13248.114;43331 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11288 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-314243) 33554432, degreeTerms% "11288 1;11291 -1;20981 -1;21235 -1;21303 -1;21448 -1;33234 -2;33748 -2;34108 -2;34528 -2;40416 -1;40509 -1;40659 -1;40765 -1;35939 -1;36221 -1;36284 -1;36521 -1;42138 -2;42279 -2;42506 -2;42674 -2;43136 -1;43212 -1;43278 -1;43331 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11291 B13248.66;20981 B13248.115;21235 B13248.69;21303 B13248.100;21448 B13248.70;33234 B13248.116;33748 B13248.73;34108 B13248.102;34528 B13248.74;33234 B13248.117;33748 B13248.77;34108 B13248.104;34528 B13248.78;40416 B13248.118;40509 B13248.81;40659 B13248.136;40765 B13248.82;35939 B13248.119;36221 B13248.85;36284 B13248.108;36521 B13248.86;42138 B13248.120;42279 B13248.89;42506 B13248.138;42674 B13248.90;42138 B13248.121;42279 B13248.93;42506 B13248.140;42674 B13248.94;43136 B13248.122;43212 B13248.97;43278 B13248.114;43331 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11288 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-478969) 67108864, degreeTerms% "11288 1;11290 -1;26695 -1;28039 -1;29273 -1;30154 -1;33234 -1;33748 -1;34108 -1;34528 -1;33870 -1;35840 -1;37574 -1;37758 -1;40416 -1;40509 -1;40659 -1;40765 -1;39320 -1;41466 -1;41591 -1;41737 -1;42138 -1;42279 -1;42506 -1;42674 -1;42381 -1;42878 -1;42959 -1;43025 -1;43136 -1;43212 -1;43278 -1;43331 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11290 B13248.123;26695 B13248.124;28039 B13248.71;29273 B13248.101;30154 B13248.72;33234 B13248.116;33748 B13248.73;34108 B13248.102;34528 B13248.74;33870 B13248.125;35840 B13248.79;37574 B13248.135;37758 B13248.80;40416 B13248.118;40509 B13248.81;40659 B13248.136;40765 B13248.82;39320 B13248.126;41466 B13248.130;41591 B13248.137;41737 B13248.88;42138 B13248.120;42279 B13248.89;42506 B13248.138;42674 B13248.90;42381 B13248.127;42878 B13248.95;42959 B13248.113;43025 B13248.96;43136 B13248.122;43212 B13248.97;43278 B13248.114;43331 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-478969) 67108864, degreeTerms% "11288 1;11290 -1;26695 -1;28039 -1;29273 -1;30154 -1;33234 -1;33748 -1;34108 -1;34528 -1;33870 -1;35840 -1;37574 -1;37758 -1;40416 -1;40509 -1;40659 -1;40765 -1;39320 -1;41466 -1;41591 -1;41737 -1;42138 -1;42279 -1;42506 -1;42674 -1;42381 -1;42878 -1;42959 -1;43025 -1;43136 -1;43212 -1;43278 -1;43331 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11288 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-171639) 16777216, degreeTerms% "11288 1;11289 -1;34867 -1;35092 -1;35293 -1;35539 -1;35939 -1;36221 -1;36284 -1;36521 -1;39320 -2;41466 -2;41591 -2;41737 -2;42138 -2;42279 -2;42506 -2;42674 -2;42381 -1;42878 -1;42959 -1;43025 -1;43136 -1;43212 -1;43278 -1;43331 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11289 B13248.66;34867 B13248.128;35092 B13248.83;35293 B13248.107;35539 B13248.84;35939 B13248.119;36221 B13248.85;36284 B13248.108;36521 B13248.86;39320 B13248.126;41466 B13248.130;41591 B13248.137;41737 B13248.88;42138 B13248.120;42279 B13248.89;42506 B13248.138;42674 B13248.90;39320 B13248.129;41466 B13248.131;41591 B13248.139;41737 B13248.92;42138 B13248.121;42279 B13248.93;42506 B13248.140;42674 B13248.94;42381 B13248.127;42878 B13248.95;42959 B13248.113;43025 B13248.96;43136 B13248.122;43212 B13248.97;43278 B13248.114;43331 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11294 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1067657) 67108864, degreeTerms% "11294 1;11300 -1;19300 -1;20726 -1;21236 -1;21449 -1;28040 -1;30155 -1;33749 -1;34529 -1;28042 -1;30157 -1;33751 -1;34530 -1;35839 -1;37760 -1;40511 -1;40768 -1;35094 -1;35541 -1;36224 -1;36524 -1;41467 -1;41740 -1;42281 -1;42678 -1;41468 -1;41741 -1;42282 -1;42679 -1;42881 -1;43028 -1;43213 -1;43332 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11300 B13248.66;19300 B13248.67;20726 B13248.68;21236 B13248.69;21449 B13248.70;28040 B13248.71;30155 B13248.72;33749 B13248.73;34529 B13248.74;28042 B13248.75;30157 B13248.76;33751 B13248.77;34530 B13248.78;35839 B13248.79;37760 B13248.80;40511 B13248.81;40768 B13248.82;35094 B13248.83;35541 B13248.84;36224 B13248.85;36524 B13248.86;41467 B13248.130;41740 B13248.88;42281 B13248.89;42678 B13248.90;41468 B13248.131;41741 B13248.92;42282 B13248.93;42679 B13248.94;42881 B13248.95;43028 B13248.96;43213 B13248.97;43332 B13248.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13280
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13296

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11294 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1279663) 67108864, degreeTerms% "11294 1;11299 -1;19767 -1;20726 -1;21307 -1;21449 -1;29278 -1;30155 -1;34113 -1;34529 -1;29280 -1;30157 -1;34115 -1;34530 -1;37575 -1;37760 -1;40661 -1;40768 -1;35299 -1;35541 -1;36290 -1;36524 -1;41593 -1;41740 -1;42509 -1;42678 -1;41594 -1;41741 -1;42510 -1;42679 -1;42962 -1;43028 -1;43279 -1;43332 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11299 B13248.66;19767 B13248.99;20726 B13248.68;21307 B13248.100;21449 B13248.70;29278 B13248.101;30155 B13248.72;34113 B13248.102;34529 B13248.74;29280 B13248.103;30157 B13248.76;34115 B13248.104;34530 B13248.78;37575 B13248.135;37760 B13248.80;40661 B13248.136;40768 B13248.82;35299 B13248.107;35541 B13248.84;36290 B13248.108;36524 B13248.86;41593 B13248.137;41740 B13248.88;42509 B13248.138;42678 B13248.90;41594 B13248.139;41741 B13248.92;42510 B13248.140;42679 B13248.94;42962 B13248.113;43028 B13248.96;43279 B13248.114;43332 B13248.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11294 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1776847) 67108864, degreeTerms% "11294 1;11298 -1;20964 -1;21236 -1;21307 -1;21449 -1;33235 -1;33749 -1;34113 -1;34529 -1;33237 -1;33751 -1;34115 -1;34530 -1;40418 -1;40511 -1;40661 -1;40768 -1;35928 -1;36224 -1;36290 -1;36524 -1;42141 -1;42281 -1;42509 -1;42678 -1;42142 -1;42282 -1;42510 -1;42679 -1;43137 -1;43213 -1;43279 -1;43332 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11298 B13248.66;20964 B13248.115;21236 B13248.69;21307 B13248.100;21449 B13248.70;33235 B13248.116;33749 B13248.73;34113 B13248.102;34529 B13248.74;33237 B13248.117;33751 B13248.77;34115 B13248.104;34530 B13248.78;40418 B13248.118;40511 B13248.81;40661 B13248.136;40768 B13248.82;35928 B13248.119;36224 B13248.85;36290 B13248.108;36524 B13248.86;42141 B13248.120;42281 B13248.89;42509 B13248.138;42678 B13248.90;42142 B13248.121;42282 B13248.93;42510 B13248.140;42679 B13248.94;43137 B13248.122;43213 B13248.97;43279 B13248.114;43332 B13248.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11294 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1386439) 67108864, degreeTerms% "11294 1;11297 -1;26675 -1;28040 -1;29278 -1;30155 -1;33235 -1;33749 -1;34113 -1;34529 -1;33857 -1;35839 -1;37575 -1;37760 -1;40418 -1;40511 -1;40661 -1;40768 -1;39296 -1;41467 -1;41593 -1;41740 -1;42141 -1;42281 -1;42509 -1;42678 -1;42370 -1;42881 -1;42962 -1;43028 -1;43137 -1;43213 -1;43279 -1;43332 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11297 B13248.66;26675 B13248.124;28040 B13248.71;29278 B13248.101;30155 B13248.72;33235 B13248.116;33749 B13248.73;34113 B13248.102;34529 B13248.74;33857 B13248.125;35839 B13248.79;37575 B13248.135;37760 B13248.80;40418 B13248.118;40511 B13248.81;40661 B13248.136;40768 B13248.82;39296 B13248.126;41467 B13248.130;41593 B13248.137;41740 B13248.88;42141 B13248.120;42281 B13248.89;42509 B13248.138;42678 B13248.90;42370 B13248.127;42881 B13248.95;42962 B13248.113;43028 B13248.96;43137 B13248.122;43213 B13248.97;43279 B13248.114;43332 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11294 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-900869) 33554432, degreeTerms% "11294 1;11296 -1;26696 -1;28042 -1;29280 -1;30157 -1;33237 -1;33751 -1;34115 -1;34530 -1;33857 -1;35839 -1;37575 -1;37760 -1;40418 -1;40511 -1;40661 -1;40768 -1;39338 -1;41468 -1;41594 -1;41741 -1;42142 -1;42282 -1;42510 -1;42679 -1;42370 -1;42881 -1;42962 -1;43028 -1;43137 -1;43213 -1;43279 -1;43332 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11296 B13248.66;26696 B13248.134;28042 B13248.75;29280 B13248.103;30157 B13248.76;33237 B13248.117;33751 B13248.77;34115 B13248.104;34530 B13248.78;33857 B13248.125;35839 B13248.79;37575 B13248.135;37760 B13248.80;40418 B13248.118;40511 B13248.81;40661 B13248.136;40768 B13248.82;39338 B13248.129;41468 B13248.131;41594 B13248.139;41741 B13248.92;42142 B13248.121;42282 B13248.93;42510 B13248.140;42679 B13248.94;42370 B13248.127;42881 B13248.95;42962 B13248.113;43028 B13248.96;43137 B13248.122;43213 B13248.97;43279 B13248.114;43332 B13248.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11294 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1022139) 67108864, degreeTerms% "11294 1;11295 -1;34869 -1;35094 -1;35299 -1;35541 -1;35928 -1;36224 -1;36290 -1;36524 -1;39296 -1;41467 -1;41593 -1;41740 -1;42141 -1;42281 -1;42509 -1;42678 -1;39338 -1;41468 -1;41594 -1;41741 -1;42142 -1;42282 -1;42510 -1;42679 -1;42370 -1;42881 -1;42962 -1;43028 -1;43137 -1;43213 -1;43279 -1;43332 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11295 B13248.66;34869 B13248.128;35094 B13248.83;35299 B13248.107;35541 B13248.84;35928 B13248.119;36224 B13248.85;36290 B13248.108;36524 B13248.86;39296 B13248.126;41467 B13248.130;41593 B13248.137;41740 B13248.88;42141 B13248.120;42281 B13248.89;42509 B13248.138;42678 B13248.90;39338 B13248.129;41468 B13248.131;41594 B13248.139;41741 B13248.92;42142 B13248.121;42282 B13248.93;42510 B13248.140;42679 B13248.94;42370 B13248.127;42881 B13248.95;42962 B13248.113;43028 B13248.96;43137 B13248.122;43213 B13248.97;43279 B13248.114;43332 B13248.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11301 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-367679) 16777216, degreeTerms% "11301 1;11306 -1;19301 -1;20727 -1;21229 -1;21450 -1;28043 -2;30170 -2;33753 -2;34532 -2;35846 -1;37782 -1;40512 -1;40779 -1;35096 -1;35543 -1;36216 -1;36526 -1;41469 -2;41755 -2;42283 -2;42694 -2;42882 -1;43029 -1;43214 -1;43333 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11306 B13248.66;19301 B13248.67;20727 B13248.68;21229 B13248.141;21450 B13248.70;28043 B13248.71;30170 B13248.72;33753 B13248.73;34532 B13248.74;28043 B13248.75;30170 B13248.76;33753 B13248.77;34532 B13248.78;35846 B13248.79;37782 B13248.80;40512 B13248.81;40779 B13248.82;35096 B13248.83;35543 B13248.84;36216 B13248.142;36526 B13248.86;41469 B13248.130;41755 B13248.88;42283 B13248.89;42694 B13248.90;41469 B13248.131;41755 B13248.92;42283 B13248.93;42694 B13248.94;42882 B13248.95;43029 B13248.96;43214 B13248.97;43333 B13248.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11301 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-76223) 4194304, degreeTerms% "11301 1;11305 -1;19789 -1;20727 -1;21333 -1;21450 -1;29326 -2;30170 -2;34159 -2;34532 -2;37588 -1;37782 -1;40662 -1;40779 -1;35325 -1;35543 -1;36319 -1;36526 -1;41595 -2;41755 -2;42511 -2;42694 -2;42963 -1;43029 -1;43280 -1;43333 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11305 B13248.66;19789 B13248.99;20727 B13248.68;21333 B13248.100;21450 B13248.70;29326 B13248.101;30170 B13248.72;34159 B13248.102;34532 B13248.74;29326 B13248.103;30170 B13248.76;34159 B13248.104;34532 B13248.78;37588 B13248.105;37782 B13248.80;40662 B13248.106;40779 B13248.82;35325 B13248.107;35543 B13248.84;36319 B13248.108;36526 B13248.86;41595 B13248.109;41755 B13248.88;42511 B13248.110;42694 B13248.90;41595 B13248.111;41755 B13248.92;42511 B13248.112;42694 B13248.94;42963 B13248.113;43029 B13248.96;43280 B13248.114;43333 B13248.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11301 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1690271) 67108864, degreeTerms% "11301 1;11304 -1;20953 -1;21229 -1;21333 -1;21450 -1;33239 -2;33753 -2;34159 -2;34532 -2;40420 -1;40512 -1;40662 -1;40779 -1;35909 -1;36216 -1;36319 -1;36526 -1;42145 -2;42283 -2;42511 -2;42694 -2;43138 -1;43214 -1;43280 -1;43333 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11304 B13248.66;20953 B13248.115;21229 B13248.141;21333 B13248.100;21450 B13248.70;33239 B13248.116;33753 B13248.73;34159 B13248.102;34532 B13248.74;33239 B13248.117;33753 B13248.77;34159 B13248.104;34532 B13248.78;40420 B13248.118;40512 B13248.81;40662 B13248.106;40779 B13248.82;35909 B13248.119;36216 B13248.142;36319 B13248.108;36526 B13248.86;42145 B13248.120;42283 B13248.89;42511 B13248.110;42694 B13248.90;42145 B13248.121;42283 B13248.93;42511 B13248.112;42694 B13248.94;43138 B13248.122;43214 B13248.97;43280 B13248.114;43333 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11301 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1509059) 67108864, degreeTerms% "11301 1;11303 -1;26703 -1;28043 -1;29326 -1;30170 -1;33239 -1;33753 -1;34159 -1;34532 -1;33874 -1;35846 -1;37588 -1;37782 -1;40420 -1;40512 -1;40662 -1;40779 -1;39339 -1;41469 -1;41595 -1;41755 -1;42145 -1;42283 -1;42511 -1;42694 -1;42383 -1;42882 -1;42963 -1;43029 -1;43138 -1;43214 -1;43280 -1;43333 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11303 B13248.123;26703 B13248.124;28043 B13248.71;29326 B13248.101;30170 B13248.72;33239 B13248.116;33753 B13248.73;34159 B13248.102;34532 B13248.74;33874 B13248.125;35846 B13248.79;37588 B13248.105;37782 B13248.80;40420 B13248.118;40512 B13248.81;40662 B13248.106;40779 B13248.82;39339 B13248.126;41469 B13248.130;41595 B13248.109;41755 B13248.88;42145 B13248.120;42283 B13248.89;42511 B13248.110;42694 B13248.90;42383 B13248.127;42882 B13248.95;42963 B13248.113;43029 B13248.96;43138 B13248.122;43214 B13248.97;43280 B13248.114;43333 B13248.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1509059) 67108864, degreeTerms% "11301 1;11303 -1;26703 -1;28043 -1;29326 -1;30170 -1;33239 -1;33753 -1;34159 -1;34532 -1;33874 -1;35846 -1;37588 -1;37782 -1;40420 -1;40512 -1;40662 -1;40779 -1;39339 -1;41469 -1;41595 -1;41755 -1;42145 -1;42283 -1;42511 -1;42694 -1;42383 -1;42882 -1;42963 -1;43029 -1;43138 -1;43214 -1;43280 -1;43333 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11301 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-404883) 16777216, degreeTerms% "11301 1;11302 -1;34871 -1;35096 -1;35325 -1;35543 -1;35909 -1;36216 -1;36319 -1;36526 -1;39339 -2;41469 -2;41595 -2;41755 -2;42145 -2;42283 -2;42511 -2;42694 -2;42383 -1;42882 -1;42963 -1;43029 -1;43138 -1;43214 -1;43280 -1;43333 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11302 B13248.66;34871 B13248.128;35096 B13248.83;35325 B13248.107;35543 B13248.84;35909 B13248.119;36216 B13248.142;36319 B13248.108;36526 B13248.86;39339 B13248.126;41469 B13248.130;41595 B13248.109;41755 B13248.88;42145 B13248.120;42283 B13248.89;42511 B13248.110;42694 B13248.90;39339 B13248.129;41469 B13248.131;41595 B13248.111;41755 B13248.92;42145 B13248.121;42283 B13248.93;42511 B13248.112;42694 B13248.94;42383 B13248.127;42882 B13248.95;42963 B13248.113;43029 B13248.96;43138 B13248.122;43214 B13248.97;43280 B13248.114;43333 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11307 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-367795) 33554432, degreeTerms% "11307 1;11313 -1;19302 -1;20728 -1;21231 -1;21451 -1;28034 -1;30159 -1;33754 -1;34533 -1;28044 -1;30171 -1;33756 -1;34534 -1;35829 -1;37764 -1;40514 -1;40780 -1;35099 -1;35545 -1;36220 -1;36529 -1;41464 -1;41756 -1;42285 -1;42695 -1;41472 -1;41757 -1;42287 -1;42696 -1;42876 -1;43030 -1;43215 -1;43334 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11313 B13248.66;19302 B13248.67;20728 B13248.68;21231 B13248.141;21451 B13248.70;28034 B13248.143;30159 B13248.72;33754 B13248.73;34533 B13248.74;28044 B13248.75;30171 B13248.76;33756 B13248.77;34534 B13248.78;35829 B13248.79;37764 B13248.80;40514 B13248.81;40780 B13248.82;35099 B13248.83;35545 B13248.84;36220 B13248.142;36529 B13248.86;41464 B13248.144;41756 B13248.88;42285 B13248.89;42695 B13248.90;41472 B13248.131;41757 B13248.92;42287 B13248.93;42696 B13248.94;42876 B13248.133;43030 B13248.96;43215 B13248.97;43334 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11307 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-804313) 33554432, degreeTerms% "11307 1;11312 -1;19790 -1;20728 -1;21334 -1;21451 -1;29320 -1;30159 -1;34160 -1;34533 -1;29327 -1;30171 -1;34161 -1;34534 -1;37578 -1;37764 -1;40663 -1;40780 -1;35327 -1;35545 -1;36321 -1;36529 -1;41596 -1;41756 -1;42512 -1;42695 -1;41597 -1;41757 -1;42513 -1;42696 -1;42964 -1;43030 -1;43281 -1;43334 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11312 B13248.66;19790 B13248.99;20728 B13248.68;21334 B13248.100;21451 B13248.70;29320 B13248.101;30159 B13248.72;34160 B13248.102;34533 B13248.74;29327 B13248.103;30171 B13248.76;34161 B13248.104;34534 B13248.78;37578 B13248.105;37764 B13248.80;40663 B13248.106;40780 B13248.82;35327 B13248.107;35545 B13248.84;36321 B13248.108;36529 B13248.86;41596 B13248.109;41756 B13248.88;42512 B13248.110;42695 B13248.90;41597 B13248.111;41757 B13248.92;42513 B13248.112;42696 B13248.94;42964 B13248.113;43030 B13248.96;43281 B13248.114;43334 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11307 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1131311) 67108864, degreeTerms% "11307 1;11311 -1;20957 -1;21231 -1;21334 -1;21451 -1;33240 -1;33754 -1;34160 -1;34533 -1;33241 -1;33756 -1;34161 -1;34534 -1;40421 -1;40514 -1;40663 -1;40780 -1;35914 -1;36220 -1;36321 -1;36529 -1;42146 -1;42285 -1;42512 -1;42695 -1;42148 -1;42287 -1;42513 -1;42696 -1;43139 -1;43215 -1;43281 -1;43334 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11311 B13248.66;20957 B13248.115;21231 B13248.141;21334 B13248.100;21451 B13248.70;33240 B13248.116;33754 B13248.73;34160 B13248.102;34533 B13248.74;33241 B13248.117;33756 B13248.77;34161 B13248.104;34534 B13248.78;40421 B13248.118;40514 B13248.81;40663 B13248.106;40780 B13248.82;35914 B13248.119;36220 B13248.142;36321 B13248.108;36529 B13248.86;42146 B13248.120;42285 B13248.89;42512 B13248.110;42695 B13248.90;42148 B13248.121;42287 B13248.93;42513 B13248.112;42696 B13248.94;43139 B13248.122;43215 B13248.97;43281 B13248.114;43334 B13248.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11307 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-273177) 16777216, degreeTerms% "11307 1;11310 -1;26658 -1;28034 -1;29320 -1;30159 -1;33240 -1;33754 -1;34160 -1;34533 -1;33841 -1;35829 -1;37578 -1;37764 -1;40421 -1;40514 -1;40663 -1;40780 -1;39276 -1;41464 -1;41596 -1;41756 -1;42146 -1;42285 -1;42512 -1;42695 -1;42344 -1;42876 -1;42964 -1;43030 -1;43139 -1;43215 -1;43281 -1;43334 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11310 B13248.66;26658 B13248.124;28034 B13248.143;29320 B13248.101;30159 B13248.72;33240 B13248.116;33754 B13248.73;34160 B13248.102;34533 B13248.74;33841 B13248.125;35829 B13248.79;37578 B13248.105;37764 B13248.80;40421 B13248.118;40514 B13248.81;40663 B13248.106;40780 B13248.82;39276 B13248.126;41464 B13248.144;41596 B13248.109;41756 B13248.88;42146 B13248.120;42285 B13248.89;42512 B13248.110;42695 B13248.90;42344 B13248.127;42876 B13248.133;42964 B13248.113;43030 B13248.96;43139 B13248.122;43215 B13248.97;43281 B13248.114;43334 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11307 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-971329) 67108864, degreeTerms% "11307 1;11309 -1;26698 -1;28044 -1;29327 -1;30171 -1;33241 -1;33756 -1;34161 -1;34534 -1;33841 -1;35829 -1;37578 -1;37764 -1;40421 -1;40514 -1;40663 -1;40780 -1;39332 -1;41472 -1;41597 -1;41757 -1;42148 -1;42287 -1;42513 -1;42696 -1;42344 -1;42876 -1;42964 -1;43030 -1;43139 -1;43215 -1;43281 -1;43334 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11309 B13248.66;26698 B13248.134;28044 B13248.75;29327 B13248.103;30171 B13248.76;33241 B13248.117;33756 B13248.77;34161 B13248.104;34534 B13248.78;33841 B13248.125;35829 B13248.79;37578 B13248.105;37764 B13248.80;40421 B13248.118;40514 B13248.81;40663 B13248.106;40780 B13248.82;39332 B13248.129;41472 B13248.131;41597 B13248.111;41757 B13248.92;42148 B13248.121;42287 B13248.93;42513 B13248.112;42696 B13248.94;42344 B13248.127;42876 B13248.133;42964 B13248.113;43030 B13248.96;43139 B13248.122;43215 B13248.97;43281 B13248.114;43334 B13248.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13296
end
