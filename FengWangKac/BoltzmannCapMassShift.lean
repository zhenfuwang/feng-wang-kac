import FengWangKac.BoltzmannCapMassProbe

/-! # Second differences across the boundary of a truncated quadratic -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

abbrev axes := EuclideanSpace.basisFun (Fin 3) ℝ

def step (s : ℝ) (i : Fin 3) := (16*s) • axes i

def change (r s : ℝ) (i : Fin 3) (z : Velocity) :=
  r^2*(cap r (z + step s i) + cap r (z - step s i) - 2*cap r z)

theorem aligned (hr : 0 < r) (hz : r/2 ≤ ‖z‖) :
    ∃ i, r/4 ≤ |⟪z,axes i⟫_ℝ| := by
  by_contra! h
  have he : ∑ i, ⟪z,axes i⟫_ℝ^2 ≤ ∑ _i : Fin 3, (r/4)^2 :=
    Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i).le 2
  rw [axes.sum_sq_inner_left z,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at he
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ r/2) hz 2]

theorem cap_scaled (hr : 0 < r) (z : Velocity) :
    r^2-‖z‖^2 ≤ r^2 * cap r z := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) _) (sq_nonneg r))
  field_simp
  exact le_rfl

theorem step_sq (s : ℝ) (i : Fin 3) : ‖step s i‖^2 = 256*s^2 := by
  rw [step,norm_smul,axes.norm_eq_one i,mul_one,Real.norm_eq_abs,sq_abs]
  ring

theorem change_bound (hr : 0 < r) (s : ℝ) (i : Fin 3) (z : Velocity) :
    0 ≤ change r s i z + 512*s^2 := by
  unfold change
  rcases le_total r ‖z‖ with hv|hv
  · rw [cap_zero hr hv,mul_zero,sub_zero]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg (cap_mem _ _).1 (cap_mem _ _).1))
      (by positivity)
  have he := cap_scaled hr (z+step s i)
  have hd := cap_scaled hr (z-step s i)
  rw [norm_add_sq_real,step_sq] at he
  rw [norm_sub_sq_real,step_sq] at hd
  have h : r^2 * cap r z = r^2-‖z‖^2 := by rw [cap_inside hr hv]; field_simp
  linarith only [he,hd,h]

theorem through_shell (hr : 0 < r) (hs : 0 ≤ s) (hsr : s ≤ r/2)
    (hz : |‖z‖-r| ≤ s) :
    ∃ i, r*s ≤ change r s i z + 512*s^2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hz
  obtain ⟨i,hi⟩ := aligned hr (show r/2 ≤ ‖z‖ by linarith)
  refine ⟨i,?_⟩
  have hsub : 2*(r^2*cap r z) ≤ r^2 - ‖z‖^2 + 3*r*s := by
    have hn := mul_le_mul (abs_le.mpr ⟨h₁,h₂⟩ : |‖z‖-r| ≤ s)
      (show ‖z‖+r ≤ 3*r by linarith) (by positivity) hs
    have hd : |‖z‖^2-r^2| ≤ s*(3*r) := by
      rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ ‖z‖+r by positivity)]
      rwa [mul_comm (‖z‖+r)]
    rcases le_total r ‖z‖ with hv|hv
    · rw [cap_zero hr hv]
      linarith only [(abs_le.mp hd).2]
    rw [cap_inside hr hv,mul_sub,mul_div_cancel₀ _ (by positivity : r^2 ≠ 0)]
    linarith only [(abs_le.mp hd).1]
  have he := cap_scaled hr (z+step s i)
  have hd := cap_scaled hr (z-step s i)
  have hv : ⟪z,step s i⟫_ℝ = 16*s*⟪z,axes i⟫_ℝ := by rw [step,real_inner_smul_right]
  rw [norm_add_sq_real,step_sq,hv] at he
  rw [norm_sub_sq_real,step_sq,hv] at hd
  unfold change
  rcases le_abs.mp hi with h|h
  · linarith only [mul_le_mul_of_nonneg_left h hs,hd,hsub,sq_nonneg s,mul_nonneg hr.le hs,
      mul_nonneg (sq_nonneg r) (cap_mem r (z+step s i)).1]
  · linarith only [mul_le_mul_of_nonneg_left h hs,he,hsub,sq_nonneg s,mul_nonneg hr.le hs,
      mul_nonneg (sq_nonneg r) (cap_mem r (z-step s i)).1]

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
