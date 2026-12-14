module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P005
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import ENReplay.Keys.P002
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02624

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01477 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-526317) 33554432, #[(⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01478, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07115, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07313, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07643, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07891, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09812, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10069, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10424, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10744, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09826, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10083, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10438, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10758, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11088, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11313, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11493, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11648, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04132 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-38939) 2097152, #[(⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7743, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04137, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16002, EN.Certificate.DegreeTransfer.P005.m1771), (EN.Certificate.SharedKeys.v16076, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16377, EN.Certificate.DegreeTransfer.P005.m1773), (EN.Certificate.SharedKeys.v16642, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P005.m1775), (EN.Certificate.SharedKeys.v16643, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17722, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17897, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v16836, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17200, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18345, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18793, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18347, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18795, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19302, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19854, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v16836, EN.Certificate.DegreeTransfer.P005.m1787), (EN.Certificate.SharedKeys.v17200, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18345, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18793, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18347, EN.Certificate.DegreeTransfer.P005.m1791), (EN.Certificate.SharedKeys.v18795, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19302, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19854, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19928, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19982, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20324, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20609, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20325, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20610, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20728, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20785, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04132 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (340057) 16777216, #[(⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04136, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16047, EN.Certificate.DegreeTransfer.P005.m1803), (EN.Certificate.SharedKeys.v16076, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16580, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16642, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16581, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16643, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17868, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17897, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v17137, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17200, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18737, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18793, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18739, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18795, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19803, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19854, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v17137, EN.Certificate.DegreeTransfer.P005.m1811), (EN.Certificate.SharedKeys.v17200, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18737, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18793, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18739, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18795, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19803, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19854, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19954, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19982, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20551, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20609, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20552, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20610, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20758, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20785, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04132 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (944595) 67108864, #[(⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04135, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16305, EN.Certificate.DegreeTransfer.P005.m1820), (EN.Certificate.SharedKeys.v16377, EN.Certificate.DegreeTransfer.P005.m1773), (EN.Certificate.SharedKeys.v16580, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16642, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v17700, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17722, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17868, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17897, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18299, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18345, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18737, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18793, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v19260, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19302, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19803, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19854, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18299, EN.Certificate.DegreeTransfer.P005.m1824), (EN.Certificate.SharedKeys.v18345, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18737, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18793, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v19260, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19302, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19803, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19854, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20276, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20324, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20551, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20609, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20691, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20728, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20758, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20785, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04132 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-509241) 67108864, #[(⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04134, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16312, EN.Certificate.DegreeTransfer.P005.m1834), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P005.m1775), (EN.Certificate.SharedKeys.v16581, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16643, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17700, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17722, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17868, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17897, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18301, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18347, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18739, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18795, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19260, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19302, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19803, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19854, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18301, EN.Certificate.DegreeTransfer.P005.m1835), (EN.Certificate.SharedKeys.v18347, EN.Certificate.DegreeTransfer.P005.m1791), (EN.Certificate.SharedKeys.v18739, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18795, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19260, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19302, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19803, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19854, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20277, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20325, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20552, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20610, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20691, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20728, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20758, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20785, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.DegreeTransfer.Extensions.x4_127_3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04132 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (454421) 67108864, #[(⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04133, EN.Certificate.DegreeTransfer.P005.m1828), (EN.Certificate.SharedKeys.v16793, EN.Certificate.DegreeTransfer.P005.m1829), (EN.Certificate.SharedKeys.v16836, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17137, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17200, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18299, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18345, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18737, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18793, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18301, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18347, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18739, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18795, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19260, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19302, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19803, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19854, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v19906, EN.Certificate.DegreeTransfer.P005.m1831), (EN.Certificate.SharedKeys.v19928, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19954, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19982, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20276, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20324, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20551, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20609, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20277, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20325, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20552, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20610, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20691, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20728, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20758, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20785, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (454421) 67108864, #[(⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01494 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1037433) 67108864, #[(⟨5, 63, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01498, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04143, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04387, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05718, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06835, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05718, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06835, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08499, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09381, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07307, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07884, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10076, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10751, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10076, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10751, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11319, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11654, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01494 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-447257) 67108864, #[(⟨5, 63, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01497, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04271, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04387, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06430, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06835, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06430, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06835, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09196, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09381, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07636, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07884, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10431, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10751, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10431, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10751, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11499, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11654, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01494 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-544413) 33554432, #[(⟨5, 63, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01496, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05282, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05718, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06430, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06835, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08403, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08499, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09196, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09381, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09819, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10076, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10431, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10751, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11094, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11319, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11499, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11654, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-544413) 33554432, #[(⟨5, 63, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01494 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1104105) 67108864, #[(⟨5, 63, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01495, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07108, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07307, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07636, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07884, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09819, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10076, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10431, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10751, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09819, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10076, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10431, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10751, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11094, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11319, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11499, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11654, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04138 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2645279) 67108864, #[(⟨6, 127, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6591, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04143, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16003, EN.Certificate.DegreeTransfer.P005.m1771), (EN.Certificate.SharedKeys.v16077, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16380, EN.Certificate.DegreeTransfer.P005.m1773), (EN.Certificate.SharedKeys.v16644, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16380, EN.Certificate.DegreeTransfer.P005.m1775), (EN.Certificate.SharedKeys.v16644, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17723, EN.Certificate.DegreeTransfer.P005.m1777), (EN.Certificate.SharedKeys.v17898, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v16835, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17199, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18346, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18794, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18346, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18794, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19303, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19855, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v16837, EN.Certificate.DegreeTransfer.P005.m1787), (EN.Certificate.SharedKeys.v17201, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18348, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18796, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18348, EN.Certificate.DegreeTransfer.P005.m1791), (EN.Certificate.SharedKeys.v18796, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19304, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19856, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19927, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19981, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20326, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20611, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20326, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20611, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20729, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20786, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04138 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (39067) 33554432, #[(⟨6, 127, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6653, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04142, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16048, EN.Certificate.DegreeTransfer.P005.m1803), (EN.Certificate.SharedKeys.v16077, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16582, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16644, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16582, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16644, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17869, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17898, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v17136, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17199, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18738, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18794, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18738, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18794, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19804, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19855, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v17138, EN.Certificate.DegreeTransfer.P005.m1811), (EN.Certificate.SharedKeys.v17201, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18740, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18796, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18740, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18796, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19805, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19856, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19953, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19981, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20553, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20611, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20553, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20611, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20759, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20786, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04138 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (7929) 1048576, #[(⟨6, 127, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04141, EN.Certificate.DegreeTransfer.P005.m1819), (EN.Certificate.SharedKeys.v16313, EN.Certificate.DegreeTransfer.P005.m1820), (EN.Certificate.SharedKeys.v16380, EN.Certificate.DegreeTransfer.P005.m1773), (EN.Certificate.SharedKeys.v16582, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16644, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v17707, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17723, EN.Certificate.DegreeTransfer.P005.m1777), (EN.Certificate.SharedKeys.v17869, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17898, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18300, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18346, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18738, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18794, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v19261, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19303, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19804, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19855, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18302, EN.Certificate.DegreeTransfer.P005.m1824), (EN.Certificate.SharedKeys.v18348, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18740, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18796, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v19262, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19304, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19805, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19856, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20278, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20326, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20553, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20611, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20692, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20729, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20759, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20786, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (7929) 1048576, #[(⟨6, 127, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02624
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02640

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04138 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-696991) 67108864, #[(⟨6, 127, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2875, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04140, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16792, EN.Certificate.DegreeTransfer.P005.m1829), (EN.Certificate.SharedKeys.v16835, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17136, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17199, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18300, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18346, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18738, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18794, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18300, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18346, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18738, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18794, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19261, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19303, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19804, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19855, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v19905, EN.Certificate.DegreeTransfer.P005.m1831), (EN.Certificate.SharedKeys.v19927, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19953, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19981, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20278, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20326, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20553, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20611, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20278, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20326, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20553, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20611, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20692, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20729, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20759, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20786, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04138 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-965195) 67108864, #[(⟨6, 127, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04139, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16794, EN.Certificate.DegreeTransfer.P005.m1836), (EN.Certificate.SharedKeys.v16837, EN.Certificate.DegreeTransfer.P005.m1787), (EN.Certificate.SharedKeys.v17138, EN.Certificate.DegreeTransfer.P005.m1811), (EN.Certificate.SharedKeys.v17201, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18302, EN.Certificate.DegreeTransfer.P005.m1824), (EN.Certificate.SharedKeys.v18348, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18740, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18796, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18302, EN.Certificate.DegreeTransfer.P005.m1835), (EN.Certificate.SharedKeys.v18348, EN.Certificate.DegreeTransfer.P005.m1791), (EN.Certificate.SharedKeys.v18740, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18796, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19262, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19304, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19805, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19856, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19905, EN.Certificate.DegreeTransfer.P005.m1831), (EN.Certificate.SharedKeys.v19927, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19953, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19981, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20278, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20326, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20553, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20611, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20278, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20326, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20553, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20611, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20692, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20729, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20759, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20786, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.DegreeTransfer.Extensions.x4_127_5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00556 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-219431) 33554432, #[(⟨4, 31, 0, 1, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 3, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00559, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01519, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01769, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02881, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03300, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02902, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03317, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03581, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03679, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00556 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-390083) 33554432, #[(⟨4, 31, 0, 1, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00569, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01476, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01769, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02813, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03300, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02854, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v03317, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03553, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03679, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00556 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-848761) 67108864, #[(⟨4, 31, 0, 1, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 2, 1, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00558, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02095, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02813, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v02881, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03300, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03202, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03553, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03581, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03679, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00556 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2274567) 67108864, #[(⟨4, 31, 0, 1, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 2, 0, 1]⟩, -1), (⟨5, 187, 4, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00557, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02227, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v02854, EN.Certificate.DegreeTransfer.P002.m0778), (EN.Certificate.SharedKeys.v02902, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03317, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03202, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03553, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03581, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03679, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01514 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-399549) 33554432, #[(⟨5, 63, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01519, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04149, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04393, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05725, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06842, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05732, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06848, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08506, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09394, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07319, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07904, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10090, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10772, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10097, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10779, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11339, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11679, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01514 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-593151) 67108864, #[(⟨5, 63, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01518, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04264, EN.Certificate.DegreeTransfer.P002.m0818), (EN.Certificate.SharedKeys.v04393, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06437, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06842, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06451, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06848, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09209, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09394, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07642, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v07904, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10452, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10772, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10459, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10779, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11524, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11679, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01514 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-122229) 8388608, #[(⟨5, 63, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01517, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05289, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05725, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06437, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06842, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08410, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08506, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09209, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09394, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09833, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10090, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10452, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10772, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11114, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11339, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11524, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11679, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01514 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-342851) 33554432, #[(⟨5, 63, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01516, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05303, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05732, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06451, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06848, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08410, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08506, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09209, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09394, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09840, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10097, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10459, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10779, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11114, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11339, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11524, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11679, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01514 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-593251) 67108864, #[(⟨5, 63, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01515, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07122, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07319, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07642, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v07904, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09833, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10090, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10452, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10772, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09840, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10097, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10459, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10779, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11114, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11339, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11524, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11679, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04144 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (620709) 67108864, #[(⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7743, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04149, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16004, EN.Certificate.DegreeTransfer.P005.m1771), (EN.Certificate.SharedKeys.v16078, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16381, EN.Certificate.DegreeTransfer.P005.m1773), (EN.Certificate.SharedKeys.v16645, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16382, EN.Certificate.DegreeTransfer.P005.m1775), (EN.Certificate.SharedKeys.v16646, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17724, EN.Certificate.DegreeTransfer.P005.m1777), (EN.Certificate.SharedKeys.v17900, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v16838, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17203, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18349, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18798, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18350, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18799, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19307, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19860, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v16838, EN.Certificate.DegreeTransfer.P005.m1787), (EN.Certificate.SharedKeys.v17203, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18349, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18798, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18350, EN.Certificate.DegreeTransfer.P005.m1791), (EN.Certificate.SharedKeys.v18799, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19307, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19860, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19929, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19984, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20329, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20615, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20330, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20616, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20732, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20790, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04144 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (394183) 67108864, #[(⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04148, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16049, EN.Certificate.DegreeTransfer.P005.m1803), (EN.Certificate.SharedKeys.v16078, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16583, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16645, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16585, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16646, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17871, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17900, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v17140, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17203, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18742, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18798, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18743, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18799, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19809, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19860, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v17140, EN.Certificate.DegreeTransfer.P005.m1811), (EN.Certificate.SharedKeys.v17203, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18742, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18798, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18743, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18799, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19809, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19860, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19956, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19984, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20557, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20615, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20558, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20616, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20763, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20790, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04144 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-498775) 67108864, #[(⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04147, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16314, EN.Certificate.DegreeTransfer.P005.m1820), (EN.Certificate.SharedKeys.v16381, EN.Certificate.DegreeTransfer.P005.m1773), (EN.Certificate.SharedKeys.v16583, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16645, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v17708, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17724, EN.Certificate.DegreeTransfer.P005.m1777), (EN.Certificate.SharedKeys.v17871, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17900, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18303, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18349, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18742, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18798, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v19265, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19307, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19809, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19860, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18303, EN.Certificate.DegreeTransfer.P005.m1824), (EN.Certificate.SharedKeys.v18349, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18742, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18798, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v19265, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19307, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19809, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19860, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20281, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20329, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20557, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20615, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20695, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20732, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20763, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20790, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04144 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (431531) 67108864, #[(⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04146, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16316, EN.Certificate.DegreeTransfer.P005.m1834), (EN.Certificate.SharedKeys.v16382, EN.Certificate.DegreeTransfer.P005.m1775), (EN.Certificate.SharedKeys.v16585, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16646, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17708, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17724, EN.Certificate.DegreeTransfer.P005.m1777), (EN.Certificate.SharedKeys.v17871, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17900, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18304, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18350, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18743, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18799, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19265, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19307, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19809, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19860, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18304, EN.Certificate.DegreeTransfer.P005.m1835), (EN.Certificate.SharedKeys.v18350, EN.Certificate.DegreeTransfer.P005.m1791), (EN.Certificate.SharedKeys.v18743, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18799, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19265, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19307, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19809, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19860, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20282, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20330, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20558, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20616, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20695, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20732, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20763, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20790, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.DegreeTransfer.Extensions.x4_127_3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04144 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-12191) 8388608, #[(⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04145, EN.Certificate.DegreeTransfer.P005.m1828), (EN.Certificate.SharedKeys.v16795, EN.Certificate.DegreeTransfer.P005.m1829), (EN.Certificate.SharedKeys.v16838, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17140, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17203, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18303, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18349, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18742, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18798, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18304, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18350, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18743, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18799, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19265, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19307, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19809, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19860, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v19907, EN.Certificate.DegreeTransfer.P005.m1831), (EN.Certificate.SharedKeys.v19929, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19956, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19984, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20281, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20329, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20557, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20615, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20282, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20330, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20558, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20616, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20695, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20732, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20763, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20790, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02640
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02656

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04144 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-12191) 8388608, #[(⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04145, EN.Certificate.DegreeTransfer.P005.m1828), (EN.Certificate.SharedKeys.v16795, EN.Certificate.DegreeTransfer.P005.m1829), (EN.Certificate.SharedKeys.v16838, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17140, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17203, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18303, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18349, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18742, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18798, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18304, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18350, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18743, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18799, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19265, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19307, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19809, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19860, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v19907, EN.Certificate.DegreeTransfer.P005.m1831), (EN.Certificate.SharedKeys.v19929, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19956, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19984, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20281, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20329, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20557, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20615, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20282, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20330, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20558, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20616, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20695, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20732, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20763, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20790, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00605 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-518813) 67108864, #[(⟨4, 31, 1, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[3, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00609, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01540, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01790, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02805, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03355, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02944, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03479, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03535, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03717, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00605 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1698329) 67108864, #[(⟨4, 31, 1, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[2, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00608, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01671, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01790, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v03028, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03355, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03069, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03479, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03608, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03717, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00605 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1996137) 33554432, #[(⟨4, 31, 1, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00607, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02042, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02805, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03028, EN.Certificate.DegreeTransfer.P002.m0821), (EN.Certificate.SharedKeys.v03355, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03098, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03535, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03608, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03717, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00605 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1910145) 67108864, #[(⟨4, 31, 1, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[2, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00606, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02253, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v02944, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03069, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03479, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03098, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03535, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03608, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03717, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01535 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (245147) 67108864, #[(⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01540, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04155, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04399, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05692, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06861, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05746, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06915, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08483, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09407, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07361, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07987, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10116, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10798, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10144, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10831, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11346, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11686, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01535 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (130055) 67108864, #[(⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01539, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04278, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04399, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06465, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06861, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06514, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06915, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09223, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09407, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07684, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07987, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10480, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10798, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10585, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10831, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11531, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11686, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01535 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-249069) 67108864, #[(⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01538, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05219, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05692, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06465, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06861, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08343, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08483, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09223, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09407, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09861, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10116, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10480, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10798, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11121, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11346, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11531, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11686, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01535 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-637375) 33554432, #[(⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01537, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05310, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05746, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06514, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06915, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08343, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08483, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09223, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09407, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09952, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10144, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10585, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10831, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11121, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11346, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11531, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11686, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01535 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1555691) 67108864, #[(⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01536, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07161, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07361, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07684, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07987, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09861, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10116, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10480, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10798, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09952, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10144, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10585, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10831, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11121, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11346, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11531, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11686, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04150 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (343235) 67108864, #[(⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7743, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04155, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16005, EN.Certificate.DegreeTransfer.P005.m1771), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16376, EN.Certificate.DegreeTransfer.P005.m1837), (EN.Certificate.SharedKeys.v16648, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16384, EN.Certificate.DegreeTransfer.P005.m1838), (EN.Certificate.SharedKeys.v16656, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17720, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17902, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v16846, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18353, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18802, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18358, EN.Certificate.DegreeTransfer.P005.m1839), (EN.Certificate.SharedKeys.v18808, EN.Certificate.DegreeTransfer.P005.m1840), (EN.Certificate.SharedKeys.v19308, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19861, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v16846, EN.Certificate.DegreeTransfer.P005.m1787), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18353, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18802, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18358, EN.Certificate.DegreeTransfer.P005.m1841), (EN.Certificate.SharedKeys.v18808, EN.Certificate.DegreeTransfer.P005.m1842), (EN.Certificate.SharedKeys.v19308, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19861, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19931, EN.Certificate.DegreeTransfer.P005.m1843), (EN.Certificate.SharedKeys.v19986, EN.Certificate.DegreeTransfer.P005.m1844), (EN.Certificate.SharedKeys.v20331, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20617, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20338, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20625, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20733, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20791, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04150 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-789613) 67108864, #[(⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04154, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16051, EN.Certificate.DegreeTransfer.P005.m1803), (EN.Certificate.SharedKeys.v16079, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16587, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16648, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16594, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16656, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17873, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17902, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v17148, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18746, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18802, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18763, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18808, EN.Certificate.DegreeTransfer.P005.m1840), (EN.Certificate.SharedKeys.v19810, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19861, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v17148, EN.Certificate.DegreeTransfer.P005.m1811), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18746, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18802, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18763, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18808, EN.Certificate.DegreeTransfer.P005.m1842), (EN.Certificate.SharedKeys.v19810, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19861, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19965, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19986, EN.Certificate.DegreeTransfer.P005.m1844), (EN.Certificate.SharedKeys.v20559, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20617, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20567, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20625, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20764, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20791, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04150 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1069963) 67108864, #[(⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04153, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16304, EN.Certificate.DegreeTransfer.P005.m1820), (EN.Certificate.SharedKeys.v16376, EN.Certificate.DegreeTransfer.P005.m1837), (EN.Certificate.SharedKeys.v16587, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16648, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v17698, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17720, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17873, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17902, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18307, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18353, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18746, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18802, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v19266, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19308, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19810, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19861, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18307, EN.Certificate.DegreeTransfer.P005.m1824), (EN.Certificate.SharedKeys.v18353, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18746, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18802, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v19266, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19308, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19810, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19861, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20283, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20331, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20559, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20617, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20696, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20733, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20764, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20791, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04150 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-233339) 67108864, #[(⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04152, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16317, EN.Certificate.DegreeTransfer.P005.m1834), (EN.Certificate.SharedKeys.v16384, EN.Certificate.DegreeTransfer.P005.m1838), (EN.Certificate.SharedKeys.v16594, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16656, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17698, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17720, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17873, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17902, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18322, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18358, EN.Certificate.DegreeTransfer.P005.m1839), (EN.Certificate.SharedKeys.v18763, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18808, EN.Certificate.DegreeTransfer.P005.m1840), (EN.Certificate.SharedKeys.v19266, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19308, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19810, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19861, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18322, EN.Certificate.DegreeTransfer.P005.m1835), (EN.Certificate.SharedKeys.v18358, EN.Certificate.DegreeTransfer.P005.m1841), (EN.Certificate.SharedKeys.v18763, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18808, EN.Certificate.DegreeTransfer.P005.m1842), (EN.Certificate.SharedKeys.v19266, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19308, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19810, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19861, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20290, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20338, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20567, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20625, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20696, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20733, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20764, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20791, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.DegreeTransfer.Extensions.x4_127_3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04150 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (692757) 67108864, #[(⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04151, EN.Certificate.DegreeTransfer.P005.m1828), (EN.Certificate.SharedKeys.v16802, EN.Certificate.DegreeTransfer.P005.m1829), (EN.Certificate.SharedKeys.v16846, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17148, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18307, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18353, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18746, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18802, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18322, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18358, EN.Certificate.DegreeTransfer.P005.m1839), (EN.Certificate.SharedKeys.v18763, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18808, EN.Certificate.DegreeTransfer.P005.m1840), (EN.Certificate.SharedKeys.v19266, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19308, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19810, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19861, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v19915, EN.Certificate.DegreeTransfer.P005.m1831), (EN.Certificate.SharedKeys.v19931, EN.Certificate.DegreeTransfer.P005.m1843), (EN.Certificate.SharedKeys.v19965, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19986, EN.Certificate.DegreeTransfer.P005.m1844), (EN.Certificate.SharedKeys.v20283, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20331, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20559, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20617, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20290, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20338, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20567, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20625, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20696, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20733, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20764, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20791, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (692757) 67108864, #[(⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02656
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02672

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00630 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2689067) 33554432, #[(⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[3, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00633, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01556, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01806, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02839, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03392, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02839, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03392, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03547, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03729, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00630 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4969211) 67108864, #[(⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[2, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 495, 5, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00632, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01688, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01806, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v03048, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03392, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03048, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03392, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03626, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03729, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00630 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3474935) 67108864, #[(⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00631, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v02121, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02839, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03048, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03392, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03156, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03547, EN.Certificate.DegreeTransfer.P002.m0813), (EN.Certificate.SharedKeys.v03626, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03729, EN.Certificate.DegreeTransfer.P002.m0775)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-3474935) 67108864, #[(⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01552 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1233) 524288, #[(⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01556, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04160, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04405, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05704, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06874, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05704, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06874, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08488, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09412, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07366, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07993, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10123, EN.Certificate.DegreeTransfer.P002.m0827), (EN.Certificate.SharedKeys.v10805, EN.Certificate.DegreeTransfer.P002.m0828), (EN.Certificate.SharedKeys.v10123, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10805, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11352, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11692, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01552 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (337927) 67108864, #[(⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01555, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04284, EN.Certificate.DegreeTransfer.P002.m0798), (EN.Certificate.SharedKeys.v04405, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06472, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06874, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06472, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06874, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09229, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09412, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07690, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07993, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10494, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10805, EN.Certificate.DegreeTransfer.P002.m0828), (EN.Certificate.SharedKeys.v10494, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10805, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11537, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11692, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01552 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-67451) 8388608, #[(⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01554, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05233, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05704, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06472, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06874, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08349, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08488, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09229, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09412, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09875, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10123, EN.Certificate.DegreeTransfer.P002.m0827), (EN.Certificate.SharedKeys.v10494, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10805, EN.Certificate.DegreeTransfer.P002.m0828), (EN.Certificate.SharedKeys.v11127, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11352, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11537, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11692, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-67451) 8388608, #[(⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01552 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-619859) 33554432, #[(⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01553, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07167, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07366, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07690, EN.Certificate.DegreeTransfer.P002.m0802), (EN.Certificate.SharedKeys.v07993, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09875, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10123, EN.Certificate.DegreeTransfer.P002.m0827), (EN.Certificate.SharedKeys.v10494, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10805, EN.Certificate.DegreeTransfer.P002.m0828), (EN.Certificate.SharedKeys.v09875, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10123, EN.Certificate.DegreeTransfer.P002.m0825), (EN.Certificate.SharedKeys.v10494, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10805, EN.Certificate.DegreeTransfer.P002.m0826), (EN.Certificate.SharedKeys.v11127, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11352, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11537, EN.Certificate.DegreeTransfer.P002.m0805), (EN.Certificate.SharedKeys.v11692, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04156 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1558713) 67108864, #[(⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6591, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6911, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7103, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7743, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04160, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16006, EN.Certificate.DegreeTransfer.P005.m1771), (EN.Certificate.SharedKeys.v16080, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16378, EN.Certificate.DegreeTransfer.P005.m1837), (EN.Certificate.SharedKeys.v16650, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16378, EN.Certificate.DegreeTransfer.P005.m1838), (EN.Certificate.SharedKeys.v16650, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17721, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17903, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v16847, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17219, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18354, EN.Certificate.DegreeTransfer.P005.m1845), (EN.Certificate.SharedKeys.v18803, EN.Certificate.DegreeTransfer.P005.m1846), (EN.Certificate.SharedKeys.v18354, EN.Certificate.DegreeTransfer.P005.m1839), (EN.Certificate.SharedKeys.v18803, EN.Certificate.DegreeTransfer.P005.m1840), (EN.Certificate.SharedKeys.v19309, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19862, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v16847, EN.Certificate.DegreeTransfer.P005.m1787), (EN.Certificate.SharedKeys.v17219, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18354, EN.Certificate.DegreeTransfer.P005.m1847), (EN.Certificate.SharedKeys.v18803, EN.Certificate.DegreeTransfer.P005.m1848), (EN.Certificate.SharedKeys.v18354, EN.Certificate.DegreeTransfer.P005.m1841), (EN.Certificate.SharedKeys.v18803, EN.Certificate.DegreeTransfer.P005.m1842), (EN.Certificate.SharedKeys.v19309, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19862, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19932, EN.Certificate.DegreeTransfer.P005.m1843), (EN.Certificate.SharedKeys.v19987, EN.Certificate.DegreeTransfer.P005.m1844), (EN.Certificate.SharedKeys.v20332, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20618, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20332, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20618, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20734, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20792, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04156 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (20191) 33554432, #[(⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6653, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6911, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7166, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04159, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16052, EN.Certificate.DegreeTransfer.P005.m1803), (EN.Certificate.SharedKeys.v16080, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16588, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16650, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16588, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16650, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17874, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17903, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v17149, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17219, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18748, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18803, EN.Certificate.DegreeTransfer.P005.m1846), (EN.Certificate.SharedKeys.v18748, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18803, EN.Certificate.DegreeTransfer.P005.m1840), (EN.Certificate.SharedKeys.v19811, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19862, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v17149, EN.Certificate.DegreeTransfer.P005.m1811), (EN.Certificate.SharedKeys.v17219, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18748, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18803, EN.Certificate.DegreeTransfer.P005.m1848), (EN.Certificate.SharedKeys.v18748, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18803, EN.Certificate.DegreeTransfer.P005.m1842), (EN.Certificate.SharedKeys.v19811, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19862, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19966, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19987, EN.Certificate.DegreeTransfer.P005.m1844), (EN.Certificate.SharedKeys.v20560, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20618, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20560, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20618, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20765, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20792, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04156 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (200467) 33554432, #[(⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04158, EN.Certificate.DegreeTransfer.P005.m1819), (EN.Certificate.SharedKeys.v16306, EN.Certificate.DegreeTransfer.P005.m1820), (EN.Certificate.SharedKeys.v16378, EN.Certificate.DegreeTransfer.P005.m1837), (EN.Certificate.SharedKeys.v16588, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16650, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v17699, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17721, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17874, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17903, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18309, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18354, EN.Certificate.DegreeTransfer.P005.m1845), (EN.Certificate.SharedKeys.v18748, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18803, EN.Certificate.DegreeTransfer.P005.m1846), (EN.Certificate.SharedKeys.v19267, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19309, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19811, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19862, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18309, EN.Certificate.DegreeTransfer.P005.m1824), (EN.Certificate.SharedKeys.v18354, EN.Certificate.DegreeTransfer.P005.m1847), (EN.Certificate.SharedKeys.v18748, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18803, EN.Certificate.DegreeTransfer.P005.m1848), (EN.Certificate.SharedKeys.v19267, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19309, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19811, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19862, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20284, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20332, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20560, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20618, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20697, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20734, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20765, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20792, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (200467) 33554432, #[(⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04156 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-524245) 33554432, #[(⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04157, EN.Certificate.DegreeTransfer.P005.m1828), (EN.Certificate.SharedKeys.v16803, EN.Certificate.DegreeTransfer.P005.m1829), (EN.Certificate.SharedKeys.v16847, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17149, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17219, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18309, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18354, EN.Certificate.DegreeTransfer.P005.m1845), (EN.Certificate.SharedKeys.v18748, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18803, EN.Certificate.DegreeTransfer.P005.m1846), (EN.Certificate.SharedKeys.v18309, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18354, EN.Certificate.DegreeTransfer.P005.m1839), (EN.Certificate.SharedKeys.v18748, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18803, EN.Certificate.DegreeTransfer.P005.m1840), (EN.Certificate.SharedKeys.v19267, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19309, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19811, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19862, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v19916, EN.Certificate.DegreeTransfer.P005.m1831), (EN.Certificate.SharedKeys.v19932, EN.Certificate.DegreeTransfer.P005.m1843), (EN.Certificate.SharedKeys.v19966, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19987, EN.Certificate.DegreeTransfer.P005.m1844), (EN.Certificate.SharedKeys.v20284, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20332, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20560, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20618, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20284, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20332, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20560, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20618, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20697, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20734, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20765, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20792, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-524245) 33554432, #[(⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01572 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1288003) 67108864, #[(⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01577, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04167, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04411, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05718, EN.Certificate.DegreeTransfer.P002.m0823), (EN.Certificate.SharedKeys.v06881, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05758, EN.Certificate.DegreeTransfer.P002.m0824), (EN.Certificate.SharedKeys.v06921, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08499, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09418, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07342, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07961, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10123, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10805, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10149, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10836, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11359, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11699, EN.Certificate.DegreeTransfer.P002.m0797)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02672
end
