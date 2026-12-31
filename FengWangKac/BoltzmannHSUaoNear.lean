import FengWangKac.BoltzmannHSUaoRadial

/-! # Exploiting small shell mass and the conditional cubic estimate -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}

structure Setup (n : ℕ) (δ ε : ℝ) : Prop where
  positive : 0 < δ
  upper : δ ≤ 1
  exponent : 0 < ε
  order : 3 ≤ ε * ((n:ℝ)+1)

def nearPrice (γ : ℝ) (n : ℕ) (M : ℝ) :=
  Morrey.price γ * shellMass n + localPrice n M * sobolevFactor^6

theorem nearPrice_nn (γ : ℝ) (n : ℕ) (hM : 0 ≤ M) : 0 ≤ nearPrice γ n M :=
  add_nonneg (mul_nonneg (Morrey.price_nonneg _) (shellMass_pos _).le)
    (mul_nonneg (localPrice_nn _ hM) (by positivity))

theorem near_cubic (hf : LogSlice h c C a A L) (hi : information h ≤ H)
    (ha : UnitTest ϕ) (hd : Setup n δ ε)
    (hM : 0 ≤ M) (hm : ∀ y, ϕ y * spread (kernel (n+1) δ) h y ≤ M) :
    Expected volume (fun p : Pair =>
      close δ (relative p) * (pull (shell n δ) ϕ p.1 * h p.1) * h p.2^3)
      (localPrice n M * (δ^(-ε)*δ^3) * (sobolevFactor^6*H^3)) := by
  have he : Expected volume (energyDensity (amplitude h)) H := by
    have hh := TimeScore.energy_control hf hi
    have hn := hh.nonneg
    exact hh.avg.trans (by linarith)
  let Q (p : Pair) :=
    close δ (relative p) * (pull (shell n δ) ϕ p.1 * h p.1) * h p.2^3
  have hg := smoothing_shell n hd.positive
  have hh := density_slice hf
  have hq : Measurable Q :=
    (((close_meas _).comp (show Measurable relative by unfold relative; fun_prop)).mul
      (((hg.pull_meas ha).comp measurable_fst).mul (hh.measurable.comp measurable_fst))).mul
        ((hh.measurable.comp measurable_snd).pow_const _)
  have hn (p) : 0 ≤ Q p := mul_nonneg
    (mul_nonneg (close_nn _ _) (mul_nonneg (hg.pull_range ha _).1 (hh.nonneg _)))
    (pow_nonneg (hh.nonneg _) _)
  have hp : 0 ≤ localPrice n M * (δ^(-ε)*δ^3) := by
    have := localPrice_nn n hM
    have := hd.positive
    positivity
  have hc := (cubic_of_energy hf he).scale hp
  have hx : Expected (volume.prod volume) (fun p : Pair => Q p.swap)
      (localPrice n M * (δ^(-ε)*δ^3) * (sobolevFactor^6*H^3)) := by
    refine Temporal.joint (hq.comp measurable_swap) (fun p => hn _) hc
      (ae_of_all _ fun w => ?_)
    have hu := (near_condition hh ha hd.positive hd.upper hd.exponent hd.order hM hm w).scale
      (pow_nonneg (hh.nonneg w) 3)
    simp only [mul_comm (h w ^ 3)] at hu
    exact hu
  rw [Measure.volume_eq_prod]
  exact Temporal.reverse hx

theorem cost_scalar (γ : ℝ) (hd : Setup n δ ε)
    (hH : 1 ≤ H) (M : ℝ) :
    δ*H*(δ^(γ+3)*Morrey.price γ*shellMass n) +
      δ^(γ+3)*((δ*H)^2)⁻¹*(localPrice n M * (δ^(-ε)*δ^3)*(sobolevFactor^6*H^3))
    ≤ δ * (δ^(γ+3-ε) * nearPrice γ n M * H) := by
  have hp := hd.positive
  have h₀ : 0 < H := zero_lt_one.trans_le hH
  have hh : 1 ≤ δ^(-ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hd.upper (neg_nonpos.mpr hd.exponent.le)
  have h₁ := Morrey.price_nonneg γ
  have h₂ := shellMass_pos n
  rw [sub_eq_add_neg,Real.rpow_add hp (γ+3) (-ε),nearPrice]
  rw [← one_mul (δ*H*(δ^(γ+3)*Morrey.price γ*shellMass n))]
  refine add_le_add (mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ δ*H*(δ^(γ+3)*Morrey.price γ*shellMass n))) le_rfl |>.trans_eq ?_
  field_simp

def influence (g h : Velocity → ℝ) (δ : ℝ) (p : Pair) :=
  close δ (relative p) * (speed p*h p.2) * (g p.1*h p.1)

theorem influence_meas (hg : Measurable g) (hh : Measurable h) (δ : ℝ) :
    Measurable (influence g h δ) :=
  (((close_meas _).comp (show Measurable relative by unfold relative; fun_prop)).mul
    (continuous_speed.measurable.mul (hh.comp measurable_snd))).mul
    ((hg.comp measurable_fst).mul (hh.comp measurable_fst))

theorem influence_nn (hg : ∀ v, 0 ≤ g v) (hh : ∀ v, 0 ≤ h v) (δ : ℝ) (p : Pair) :
    0 ≤ influence g h δ p :=
  mul_nonneg (mul_nonneg (close_nn _ _) (mul_nonneg (speed_nonneg _) (hh _)))
    (mul_nonneg (hg _) (hh _))

theorem near_price (hf : LogSlice h c C a A L) (hγ : VerySoft γ)
    (hi : information h ≤ H) (hH : 1 ≤ H) (ha : UnitTest ϕ) (hd : Setup n δ ε)
    (hM : 0 ≤ M) (hm : ∀ y, ϕ y * spread (kernel (n+1) δ) h y ≤ M) :
    Expected (radialPairs γ) (influence (pull (shell n δ) ϕ) h δ)
      (δ * (δ^(γ+3-ε) * nearPrice γ n M * H)) := by
  have hg := smoothing_shell n hd.positive
  have hh := density_slice hf
  have hp := hd.positive
  have h₀ : 0 < H := zero_lt_one.trans_le hH
  have h₁ := (localRate_partner hh (hg.pull_meas ha) (hg.pull_range ha) hγ hp).scale
    (mul_nonneg hp.le h₀.le)
  have h₂ := (near_cubic hf hi ha hd hM hm).scale
    (by positivity : 0 ≤ δ^(γ+3)*((δ*H)^2)⁻¹)
  rw [TimeScore.radial_expected]
  refine ((h₁.add h₂).trans (cost_scalar γ hd hH M)).mono
    ((continuous_speed.measurable.pow_const _).mul
      (influence_meas (hg.pull_meas ha) hh.measurable _))
    (fun p => mul_nonneg (Real.rpow_nonneg (speed_nonneg p) _)
      (influence_nn (fun v => (hg.pull_range ha v).1) hh.nonneg _ _)) (fun p => ?_)
  have he := radial_scalar hγ hp (mul_pos hp h₀) (hh.nonneg p.2) (relative p)
  simp only [influence,speed]
  linarith only [mul_le_mul_of_nonneg_right he
    (mul_nonneg (hg.pull_range ha p.1).1 (hh.nonneg p.1))]

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
