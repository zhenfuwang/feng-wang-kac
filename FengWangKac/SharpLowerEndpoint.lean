import FengWangKac.SharpLowerKacMoment

/-! # Moment convergence for every admissible one-label observable -/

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
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}
open First
variable {H₁ H₂ : Velocity × Velocity → ℝ}
variable {φ ψ : Velocity → ℝ}
variable {v w : Velocity}

theorem observable_moment (ha : Admissible φ) (hl : 0 < l) (hL : 0 < L) (hr : 0 < r) :
    ∃ B, ∀ f, ∀ hf : GaussianProfile l L f,
      Ghost.Moment (law (hf.toPositiveDensity.law : Measure Velocity) 1) r
        (fun V => φ (V 0) ^ 2) B := by
  obtain ⟨C,hC,hb⟩ := ha.growth
  have hr' := Nat.mul_pos (by decide : 0 < 4) hr
  let b := 1 + bracketCost l L (4*r)
  have hh : 1 ≤ b := le_add_of_nonneg_right (bracketCost_nonneg hl hL hr')
  refine ⟨C^2 * b,fun f hf => ?_⟩
  obtain ⟨hi,hv⟩ := bracket_power hl hL hf hr'
  let μ := (hf.toPositiveDensity.law : Measure Velocity)
  have hc : Continuous bracket := by unfold bracket; fun_prop
  have ht : Ghost.Moment μ r (fun v => bracket v ^ 4) b := by
    refine ⟨zero_le_one.trans hh,ae_of_all _ fun v => by positivity,by fun_prop,?_,?_⟩
    · simp_rw [← pow_mul]
      exact hi
    · simp_rw [← pow_mul]
      exact hv.trans ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hh hr.ne'))
  have hm := (ht.scale_left (sq_nonneg C)).pull
    (measurePreserving_eval (fun _ : Fin 1 => μ) (0 : Fin 1))
  refine hm.of_le ((ha.smooth.continuous.comp (continuous_apply (0 : Fin 1))).pow 2).aemeasurable
    (ae_of_all _ fun _ => sq_nonneg _) ?_
  filter_upwards with V
  have he := pow_le_pow_left₀ (abs_nonneg _) (hb (V 0)) 2
  rw [sq_abs,← bracket_sq,mul_pow,← pow_mul] at he
  exact he

theorem Bounds.one_value (h : Bounds l L D p M F f)
    (ha : Admissible φ) (hn : 1 ≤ n) (i : Fin n)
    (hi : FiniteEnergy F) (hj : FiniteEnergy (tensorDensity (N := 1) f)) :
    oneGap hn F f φ = labelValue F φ i - mean f φ := by
  let e : Fin 1 ↪ Fin n := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  have hm := ha.smooth.continuous.measurable
  obtain ⟨he,he'⟩ := marginal_test h.profile.toPositiveDensity h.law.pair h.law.exchangeable
    hn e (g := fun V => φ (V 0)) (hm.comp (measurable_pi_apply _))
  rw [oneGap,gap_eq (he.mp (hi.label ha i)) (hj.label ha 0)]
  exact congrArg₂ (· - ·) he'.symm (product_value h.profile.toPositiveDensity hm 0)

theorem Control.endpoint (h : Control l L D p M J u) (ha : Admissible φ) :
    ∃ B ≥ (0:ℝ), ∀ s : Sample u, ∀ i : Fin s.n,
      |labelValue s.density φ i - mean s.ref φ| ≤ B / s.n := by
  obtain ⟨r,hr,hr'⟩ := choose_order h.window.exponent
  obtain ⟨b,hb⟩ := observable_moment ha h.window.lower h.window.upper hr
  refine ⟨√(2*D)*√((M+2)*b),by positivity,fun s i => ?_⟩
  have hd := h.bounds s
  obtain ⟨hi,hc⟩ := hd.marginal_power h.window.exponent s.pos
  have hp := hd.rate.pair zero_lt_one s.pos
  obtain ⟨hj,hj'⟩ := sum_moment hd.profile.toPositiveDensity hp h.window.exponent hr hr'
    hi hc (hb _ hd.profile)
  have he := test_bound hp (X := fun V => φ (V 0))
    (ha.smooth.continuous.comp (continuous_apply (0 : Fin 1))).aemeasurable hj
    (hd.rate.entropy zero_lt_one s.pos) hj'
  have hh := hd.one_value ha s.pos i (h.finite s)
    (finite_product h.window.lower h.window.upper zero_lt_one hd.profile hd.cont)
  have hD := h.window.coeff
  rw [← hh]
  rw [Nat.cast_one,← mul_assoc (2:ℝ),sqrt_mul (by positivity),
    sqrt_sq (by positivity : (0:ℝ) ≤ 1 / s.n)] at he
  exact he.trans_eq (by ring)

end FengWangKac.Sharp.Lower
