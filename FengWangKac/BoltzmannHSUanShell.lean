import FengWangKac.BoltzmannHSUanKernel

/-! # A shell kernel bounding the one-sided change of a smoothing kernel -/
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

def shell (n : ℕ) (δ : ℝ) (v : Velocity) :=
  scale (n+1) δ * core n (δ⁻¹ • v)

def shellMass (n : ℕ) := area n / area (n+1)

theorem shellMass_pos (n : ℕ) : 0 < shellMass n := div_pos (area_pos n) (area_pos _)

theorem shell_eq (n : ℕ) (hd : 0 < δ) (v : Velocity) :
    shell n δ v = shellMass n * kernel n δ v := by
  have h₁ := area_pos n
  have h₂ := area_pos (n+1)
  rw [shell,shellMass,kernel,scale,scale]
  field_simp

theorem shell_int (n : ℕ) (hd : 0 < δ) : Integrable (shell n δ) := by
  simp only [funext (shell_eq n hd)]
  exact (kernel_int n hd).const_mul _

theorem shell_mass (n : ℕ) (hd : 0 < δ) : (∫ v, shell n δ v) = shellMass n := by
  simp only [shell_eq n hd]
  rw [integral_const_mul,kernel_mass n hd,mul_one]

theorem shell_smooth (n : ℕ) (δ : ℝ) : ContDiff ℝ 2 (shell n δ) :=
  contDiff_const.mul ((core_smooth n).comp (contDiff_const.smul contDiff_id))

theorem shell_range (n : ℕ) (hd : 0 < δ) (v : Velocity) :
    shell n δ v ∈ Icc (0:ℝ) (scale (n+1) δ) :=
  ⟨mul_nonneg (scale_pos _ hd).le (core_range _ _).1,
    mul_le_of_le_one_right (scale_pos _ hd).le (core_range _ _).2⟩

theorem shell_zero (n : ℕ) (hd : 0 < δ) (hv : δ ≤ ‖v‖) : shell n δ v = 0 := by
  rw [shell_eq n hd,kernel_zero n hd hv,mul_zero]

theorem pow_drop (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^(n+1)-y^(n+1) ≤ ((n:ℝ)+1)*x^n*|x-y| := by
  rcases le_total x y with h|h
  · exact le_trans (sub_nonpos.mpr (pow_le_pow_left₀ hx h _)) (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have h₀ := mul_le_mul_of_nonneg_left ih hx
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy h (n+1)) (sub_nonneg.mpr h)
    rw [pow_succ x n] at h₀ h₁
    rw [pow_succ x (n+1),pow_succ y (n+1),pow_succ x n]
    linarith only [h₀,h₁]

theorem one_sided (n : ℕ) :
    ∃ J > (0:ℝ), ∀ ⦃δ : ℝ⦄, 0 < δ → ∀ v w : Velocity,
      kernel (n+1) δ v - kernel (n+1) δ w ≤
        (J*δ⁻¹)*‖v-w‖ * shell n δ v := by
  obtain ⟨L,hL,hl⟩ := bump_lip
  refine ⟨((n:ℝ)+1+1)*L,by positivity,fun δ hd v w => ?_⟩
  have hh := pow_drop (n+1) (x := bump (δ⁻¹ • v)) (y := bump (δ⁻¹ • w))
    bump.nonneg bump.nonneg
  have he := hl (δ⁻¹ • v) (δ⁻¹ • w)
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ δ⁻¹)] at he
  have h := hh.trans (mul_le_mul_of_nonneg_left he
    (mul_nonneg (by positivity) (pow_nonneg bump.nonneg _)))
  push_cast at h
  rw [kernel,kernel,shell,← mul_sub]
  unfold core
  exact (mul_le_mul_of_nonneg_left h (scale_pos _ hd).le).trans_eq (by ring)

theorem kernel_lip (n : ℕ) (hd : 0 < δ) :
    ∃ J > (0:ℝ), ∀ v w : Velocity,
      |kernel (n+1) δ v - kernel (n+1) δ w| ≤ J * ‖v-w‖ := by
  obtain ⟨J,hJ,h⟩ := one_sided n
  have hp := scale_pos (n+1) hd
  have hi (v w : Velocity) : kernel (n+1) δ v - kernel (n+1) δ w ≤
      J*δ⁻¹ * scale (n+1) δ * ‖v-w‖ :=
    (h hd v w).trans ((mul_le_mul_of_nonneg_left (shell_range n hd v).2
      (by positivity)).trans_eq (by ring))
  refine ⟨J*δ⁻¹ * scale (n+1) δ,by positivity,fun v w => abs_le.mpr ⟨?_,hi v w⟩⟩
  have hh := hi w v
  rw [norm_sub_rev] at hh
  linarith

theorem shell_majorant (n : ℕ) (hd : 0 < δ)
    (hn : 3 ≤ ε * ((n:ℝ)+1)) (hu : δ ≤ 1) (v : Velocity) :
    shell n δ v ≤ δ^(-ε) * kernel (n+1) δ v + (area (n+1))⁻¹ := by
  have ha := area_pos (n+1)
  have hs := scale_pos (n+1) hd
  rw [shell,kernel,core,core]
  let x := bump (δ⁻¹ • v)
  have hx : 0 ≤ x := bump.nonneg
  rcases le_total x (δ^ε) with h|h
  · have ht : x^(n+1) ≤ δ^3 := by
      refine (pow_le_pow_left₀ hx h (n+1)).trans ?_
      rw [← Real.rpow_mul_natCast hd.le]
      exact (Real.rpow_le_rpow_of_exponent_ge hd hu (by push_cast; exact hn :
        (↑(3:ℕ):ℝ) ≤ ε*(↑(n+1:ℕ):ℝ))).trans_eq (Real.rpow_natCast _ _)
    refine le_add_of_nonneg_of_le (mul_nonneg (by positivity)
      (mul_nonneg hs.le (pow_nonneg hx _))) ?_
    exact (mul_le_mul_of_nonneg_left ht hs.le).trans_eq (by rw [scale]; field_simp)
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  have hh : 1 ≤ δ^(-ε)*x := by
    rw [Real.rpow_neg hd.le,le_inv_mul_iff₀ (by positivity),mul_one]
    exact h
  exact (le_mul_of_one_le_left (mul_nonneg hs.le (pow_nonneg hx (n+1))) hh).trans_eq
    (by rw [pow_succ]; ring)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
