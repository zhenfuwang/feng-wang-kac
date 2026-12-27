import FengWangKac.SharpLowerWindow
import FengWangKac.SharpLowerHardy
import FengWangKac.SharpFirstSingular

/-! # Two-label observables and a single Gaussian majorant for all reference products -/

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
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}

def two (K : Velocity × Velocity → ℝ) (V : Configuration 2) := K (V 0,V 1)
def singular (V : Configuration 2) := inverse (V 0) (V 1)

theorem two_meas (h : Measurable K) : Measurable (two K) :=
  h.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

theorem singular_meas : Measurable singular := two_meas inverse_meas

theorem singular_nonneg (V : Configuration 2) : 0 ≤ singular V := inverse_nonneg _ _

def select (hij : i ≠ j) : Fin 2 ↪ Fin n where
  toFun := ![i,j]
  inj' := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [hij,hij.symm]

theorem Bounds.pair_test (h : Bounds l L D p M F f) (hn : 2 ≤ n)
    (hij : i ≠ j) (hk : Measurable K) :
    (Integrable (fun V => F V * K (V i,V j)) ↔
      Integrable (fun V => marginalDensity hn F V * two K V)) ∧
    (∫ V, F V * K (V i,V j)) = ∫ V, marginalDensity hn F V * two K V :=
  marginal_test h.profile.toPositiveDensity h.law.pair h.law.exchangeable hn
    (select hij) (two_meas hk)

theorem Bounds.marginal_hardy (h : Bounds l L D p M F f) (hn : 2 ≤ n)
    (hh : PairHardy F J) :
    Integrable (fun V => marginalDensity hn F V * singular V ^ 2) ∧
    (∫ V, marginalDensity hn F V * singular V ^ 2) ≤ J := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,hn⟩
  have hij : i ≠ j := by simp [i,j]
  obtain ⟨hi,hb⟩ := hh i j hij
  obtain ⟨he,he'⟩ := h.pair_test hn hij (inverse_meas.pow_const 2)
  exact ⟨he.mp hi,he'.symm.trans_le hb⟩

structure Majorant (l L : ℝ) (W : Configuration 2 → ℝ) : Prop where
  positive : ∀ V, 0 < W V
  integrable : Integrable W
  square : Integrable (fun V => W V * singular V ^ 2)
  bound : ∀ {f : Velocity → ℝ}, GaussianProfile l L f → Continuous f →
    ∀ᵐ V ∂volume, tensorDensity f V ≤ W V

open ShortTail in
theorem majorant (hl : 0 < l) (hL : 0 < L) : ∃ W, Majorant l L W := by
  let a := min l 1
  let C := envelopeCost l L
  have ha : 0 < a := lt_min hl zero_lt_one
  have hr := one_div_pos.mpr ha
  have hs := First.scale_pos ha C 2
  let c := exp (-2 * (2:ℝ)) / First.scale a C 2
  let g := reference (1/a)
  refine ⟨fun V => c * tensorDensity g V,
    fun V => mul_pos (div_pos (exp_pos _) hs) (tensorDensity_pos (reference_pos hr) V),
    (tensorDensity_integrable (reference_integrable hr)).const_mul _,?_,?_⟩
  · have hh := (volume_preserving_finTwoArrow Velocity).integrable_comp_of_integrable
      (reference_inverse_square hr)
    have he : Integrable (fun V : Configuration 2 =>
        ‖V 0 - V 1‖⁻¹ ^ 2 * (g (V 0) * g (V 1))) := hh
    refine (he.const_mul c).congr (ae_of_all _ fun V => ?_)
    simp only [tensorDensity,Fin.prod_univ_two,singular,inverse]
    ring
  · intro f hf hc
    have hu := (First.scaled ha (product_envelope hl hL hf hc 2)).plain hr
    filter_upwards [hu] with V hv
    rw [mul_comm,← mul_div_assoc,le_div_iff₀ hs,mul_comm]
    simpa only [g,C,a,Nat.cast_ofNat,mul_comm] using hv

end FengWangKac.Sharp.Lower
