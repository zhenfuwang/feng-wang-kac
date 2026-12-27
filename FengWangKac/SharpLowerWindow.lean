import FengWangKac.SharpLowerMatching
import FengWangKac.SharpLocalUpper

/-! # Choosing the block estimates uniformly on a fixed time interval -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}

/-- Time-uniform controls for all weak solutions with the prescribed initial product. -/
structure Window (l L D p M T : ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  lower : 0 < l
  upper : 0 < L
  coeff : 0 < D
  exponent : 1 < p
  moment : 0 < M
  bounds : ∀ {n : ℕ}, 0 < n → ∀ P : ℝ → Configuration n → ℝ, IsWeakKacSolution P →
    P 0 =ᵐ[volume] tensorDensity (u 0) → ∀ t ∈ Icc 0 T, Bounds l L D p M (P t) (u t)

theorem window (hU : 0 ≤ U) (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hu : Reference l L U H u) (hm : ∀ t, 0 ≤ t → (∫ v, u t v • v) = 0)
    (hj : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hd : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)) :
    ∃ D p M, Window l L D p M T u := by
  obtain ⟨D,hD,hs⟩ := local_rates_of_reference hu.lower hu.upper hU hH hT
  obtain ⟨p,⟨hp,_⟩,M,hM,ha⟩ := all_powers hu.lower hu.upper hU hH hT
  have ht (v : Velocity) : ContinuousOn (fun t => u t v) (Ici 0) :=
    hj.comp (continuous_id.prodMk (continuous_const (y := v))).continuousOn
      fun t h => ⟨h,mem_univ _⟩
  refine ⟨D,p,M,hu.lower,hu.upper,hD,hp,hM,?_⟩
  intro n hn P hP h₀ t hT'
  obtain ⟨_,_,_,h⟩ := (ha u hu ht hd hn P hP).1 h₀
  have hg := hu.profile t hT'.1
  have hc := (hu.diff t hT'.1).continuous
  have he := transfer_law hu.lower hu.upper hn (hu.profile 0 le_rfl)
    (hu.diff 0 le_rfl).continuous hg hc hP h₀ hT'.1
  exact ⟨hg,hc,hm t hT'.1,he,(hs u hu hj hd hn P hP h₀).pointwise t hT',
    (h.moments t hT').1,(h.moments t hT').2⟩

/-- The single moment which has to move both in the limit and at first order in 1/N. -/
def Separation (A : Velocity →L[ℝ] Velocity) (u : ℝ → Velocity → ℝ) (t : ℝ) : Prop :=
  sigma A (u 0) ≠ sigma A (u t) ∧
  ∃ a > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ P : ℝ → Configuration n → ℝ, IsWeakKacSolution P →
    P 0 =ᵐ[volume] tensorDensity (u 0) → ∀ i : Fin n,
    a / n ≤ |cov A (P t) i i - sigma A (u t)|

def SharpAt (u : ℝ → Velocity → ℝ) (t : ℝ) : Prop :=
  ∃ b > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ P : ℝ → Configuration n → ℝ, IsWeakKacSolution P →
    P 0 =ᵐ[volume] tensorDensity (u 0) → Matching b (P t) (u t)

theorem Window.sharp (h : Window l L D p M T u) (ht : t ∈ Icc 0 T)
    (hs : Separation A u t) : SharpAt u t := by
  obtain ⟨hs,a,ha,he⟩ := hs
  let b := min a (|sigma A (u 0) - sigma A (u t)|/4)
  have hb : 0 < b := lt_min ha (div_pos (abs_pos.mpr (sub_ne_zero.mpr hs)) (by norm_num))
  have hm : 4*b ≤ |sigma A (u 0) - sigma A (u t)| := by
    linarith only [show b ≤ |sigma A (u 0) - sigma A (u t)|/4 from min_le_right _ _]
  obtain ⟨r,hr,hr'⟩ := choose_order h.exponent
  have hu := tendsto_const_nhds.div_atTop (a := diagonalCost A l L D M r)
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨matchingConstant A l L D M b r,distanceConstant_pos hb _ _,?_⟩
  filter_upwards [he,eventually_ge_atTop 2,hu.eventually (ge_mem_nhds (by positivity :
    (0:ℝ) < 2*b))] with n hn hn' hu'
  intro P hP h₀
  have hn₀ : 0 < n := by omega
  have h₁ := h.bounds hn₀ P hP h₀ 0 ⟨le_rfl,ht.1.trans ht.2⟩
  have h₂ := h.bounds hn₀ P hP h₀ t ht
  let i : Fin n := ⟨0,hn₀⟩
  let j : Fin n := ⟨1,hn'⟩
  have hij : i ≠ j := by simp [i,j]
  obtain ⟨hc,hd⟩ := conserved_covariances h.lower h.upper h₁.profile h₁.cont h₁.centered
    hP h₀ ht.1 A hij
  intro k hk
  exact h₂.matching h.lower h.upper h.coeff.le h.exponent hr hr' hn' hc hb hd hm hu'
    ((div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans (hn P hP h₀ i)) hk

end FengWangKac.Sharp.Lower
