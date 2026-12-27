import FengWangKac.SharpBalancePointwise
import FengWangKac.SharpSmoothLocalFirst

/-! # From a two-point estimate for smoothed samples to the first entropy rate -/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux Cross Common

variable {N r : ℕ} {hn : 1 ≤ N} {l L G H p M K d a b h T t η : ℝ}
  {u g : ℝ → Velocity → ℝ} {P : ℝ → Configuration N → ℝ}
  {A : ℝ → Configuration N → Configuration N}

def Differences (l L G H c Q η K : ℝ) (r n₀ : ℕ) : Prop :=
  ∀ {n : ℕ}, 0 < n → n₀ ≤ n → ∀ x : Sample l L G H c Q,
    x.now.h = smoothingRadius n η →
    ∃ W, DifferenceBound n r x.now.ref x.g (First.phi x.g x.now.ref) W
      (budget n K (firstAction x.g x.now.ref))

theorem smooth_rate {n₀ : ℕ}
    (ht : 0 ≤ T) (hu : Reference l L G H u)
    (hc : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hp : 1 < p) (hp' : p ≤ 2) (hM : 0 < M) (ha : AllPowers u T p M)
    (hη : 0 < η) (hr : 0 < r) (hr' : 2-p + (r:ℝ)⁻¹ ≤ 1)
    (hz : 0 < a) (z : Separation l L G p M a b d)
    (hK : 1 ≤ K)
    (hd : Differences (lowerScale l L) (upperScale l L) G H
      (commonExponent l L p) (commonTail l L M) η K r n₀) :
    SmoothFirstBound u T η
      (First.rateConstant (a/4) (trajectoryCost l L G H p M K d r) M T)
      (max n₀ (3*(8*(8*r+4)))) := by
  intro n hn hsize F hF h₀
  let h := smoothingRadius n η
  have hh : 0 < h := smoothingRadius_pos hn η
  have hh' : h ≤ 1 := smoothingRadius_le_one hn hη.le
  have hb : (n:ℝ) * h^2 ≤ 1 := smoothingRadius_budget hn hη.le
  obtain ⟨hs,hq⟩ := max_le_iff.mp hsize
  have hq' : 8*(8*(r:ℝ)+4) ≤ ↑(n/3) := by
    exact_mod_cast (show 8*(8*r+4) ≤ n/3 by omega)
  obtain ⟨A,g,e,hw⟩ := First.realization hn ht hu hc ha hh hh' hb hF h₀
  obtain ⟨hi,he⟩ := e.chain ht hu hp hM ha hh hh' hb hw
  have hB : 0 ≤ trajectoryCost l L G H p M K d r :=
    rateCost_nonneg _ _ _ _ _ _ _ _ _ _ _
  refine First.rate (f := fun t => smooth h (u t)) (g := g) hn (by positivity) hB hM.le ht
    (fun t h => (e.transfer t h.1).pair) (fun t h => e.positive t h.1)
    (fun t h => e.regular.repr t h.1) h₀ hw hi he ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    snapshots e hu hp hp' hM ha hh hh' hb hw hr hr' hq'] with t ht' s
  obtain ⟨x,hx,hy,hg⟩ := hu.sample hn hh hh' hb hp ha hF h₀ e.regular t (Ioc_subset_Icc_self ht')
  obtain ⟨W,hW⟩ := hd hn hs x hx
  rw [hy,hg] at hW
  exact pointwise s z hu hp hM hh hh' hn hb ht'.1 hK hW

end FengWangKac.Sharp.Balance
