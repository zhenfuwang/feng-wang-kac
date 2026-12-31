import FengWangKac.BoltzmannHSEaiTurn

/-! # Negative powers of comparable collision speeds -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

theorem negative_power (hd : 0 < d) (hs : d/4 ≤ s) (hγ : γ ≤ 0)
    (hn : -γ ≤ (n : ℝ)) : s^γ ≤ 4^n*d^γ := by
  have hi := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < d/4) hs hγ
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hn
  rw [Real.rpow_neg (by norm_num),Real.rpow_natCast] at hh
  rw [Real.div_rpow hd.le (by norm_num),div_eq_mul_inv] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (mul_comm _ _))

theorem comparable_power (hγ : γ ∈ Icc (-3:ℝ) 0) (hd : 0 < d)
    (hs : d/4 ≤ s) : s^γ ≤ 64*d^γ := by
  rw [show (64:ℝ) = 4^3 by norm_num]
  exact negative_power hd hs hγ.2
    (show -γ ≤ ((3:ℕ):ℝ) by push_cast; linarith [hγ.1])

theorem comparable_deriv (hγ : γ ∈ Icc (-3:ℝ) 0) (hd : 0 < d)
    (hs : d/4 ≤ s) :
    |s^γ-d^γ| ≤ 768*d^γ/d*|s-d| := by
  have he (a : ℝ) (ha : a ∈ Ici (d/4)) :
      HasDerivAt (fun t : ℝ => t^γ) (γ * a^(γ-1)) a :=
    Real.hasDerivAt_rpow_const (.inl ((show 0 < d/4 by positivity).trans_le ha).ne')
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs (s-d)]
  refine (convex_Ici (d/4)).norm_image_sub_le_of_norm_deriv_le
    (fun a ha => (he a ha).differentiableAt) ?_ (mem_Ici.mpr (by linarith)) hs
  intro a ha
  have ht : 0 < a := (show 0 < d/4 by positivity).trans_le ha
  rw [(he a ha).deriv,norm_mul,Real.norm_eq_abs,
    Real.norm_of_nonneg (show 0 ≤ a^(γ-1) by positivity)]
  have hi := negative_power hd ha (by linarith [hγ.2] : γ-1 ≤ 0)
    (show -(γ-1) ≤ ((4:ℕ):ℝ) by push_cast; linarith [hγ.1])
  rw [Real.rpow_sub hd,Real.rpow_one] at hi
  have hg : |γ| ≤ 3 := abs_le.mpr ⟨hγ.1,by linarith [hγ.2]⟩
  exact (mul_le_mul hg hi (by positivity) (by norm_num)).trans_eq (by ring)

theorem speed_gap (v w x : Velocity) : |speed (v,w)-‖x-w‖| ≤ ‖v-x‖ := by
  simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (v-w) (x-w)

theorem speed_near (hv : ‖v-x‖ ≤ ‖x-w‖/2) :
    ‖x-w‖/4 ≤ speed (v,w) := by
  linarith [(abs_le.mp (speed_gap v w x)).1,norm_nonneg (x-w)]

theorem endpoint_soft (hν : ν₀ ∈ Ioo (0:ℝ) (1/2)) (hγ : γ = -2-2*ν₀) :
    γ ∈ Icc (-3:ℝ) 0 := by constructor <;> linarith [hν.1,hν.2]

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
