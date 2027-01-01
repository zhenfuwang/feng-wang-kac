import FengWangKac.BoltzmannApproxCapsDecay
import FengWangKac.BoltzmannTailRegularityCutoff
import FengWangKac.BoltzmannCapMassInterval

/-! # Uniform control of heavy velocity weights at the starting radius -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace ApproximationCaps
open CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {b₁ b' : Angular} {β₁ : ℝ → ℝ} {ν₁ l₁ D₁ c₁ C₁ G₁ N₁ j₁ θ₁ : ℝ}
variable {π₁ : CapMass.Powers κ ν₀ j} {π₂ : CapMass.Powers κ ν₁ j}

theorem common_ball (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ c₀ > (0:ℝ), ∀ i, ∀ t ≥ 0, LowerBall (S.path i t) c₀ := by
  obtain ⟨c,A,h⟩ := CompactChaos.all_floor S hb
  have hc := (h 0 0 le_rfl).amplitude
  have ha := (h 0 0 le_rfl).exponent
  refine ⟨c*exp (-A*10^2),by positivity,fun i t ht => ae_of_all _ fun w => ?_⟩
  intro hz
  refine le_trans ?_ ((h i t ht).lower w)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (norm_nonneg w) hz 2) (neg_nonpos.mpr ha.le))) hc.le

theorem light (S : Scheme b γ f) (hk : 0 < κ) (hm : κ < m)
    (K : ℝ) (n : ℕ) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, ∀ t ≥ 0,
      Growth (S.path i t) r K m → Kato.Light (S.path i t) r κ ε n := by
  let z := (m-κ)/(n+1)
  have hz : 0 < z := div_pos (sub_pos.mpr hm) (by positivity)
  have hz' : 0 < m-z*n-κ := by
    have he : z*((n:ℝ)+1) = m-κ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨j,hj⟩ := exists_nat_gt (κ/z)
  have hj' := (div_lt_iff₀ hz).mp hj
  have hj₀ : 0 < j := by exact_mod_cast (lt_trans (div_pos hk hz) hj)
  obtain ⟨M,hM,h₁⟩ := S.moments (j+n)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,small_cost hz' hε K,
    small_cost (sub_pos.mpr hj') hε (3^(j+n)*M)] with r hr h₂ h₃
  intro i t ht h x
  have hd := S.densities i ht
  have hr' := hr.1
  by_cases hx : 1+‖x‖ ≤ r^(-z)
  · refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hx n)
      ((CapMass.sample_peak hd hr' x).trans (h _ hr' le_rfl hr.2))
      (CapMass.cap_nonneg hd _ _) (by positivity)).trans ?_
    rw [← Real.rpow_mul_natCast hr'.le]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hr'.le κ))
    rw [mul_left_comm,← Real.rpow_add hr',mul_assoc,← Real.rpow_add hr']
    congr 2
    ring
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice i ht
  have h₄ := position_cost hd hr' hr.2 (n := j+n) (M := M)
    ⟨Relaxation.weight_int hs (by omega),h₁ i t ht⟩ x
  rw [pow_add (1+‖x‖),mul_assoc] at h₄
  have h₅ := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.rpow_nonneg hr'.le _) (le_of_not_ge hx) j)
    (mul_nonneg (by positivity) (CapMass.cap_nonneg hd r x))).trans h₄
  rw [← Real.rpow_mul_natCast hr'.le,neg_mul,mul_comm z,Real.rpow_neg hr'.le,
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr' _)] at h₅
  refine h₅.trans ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hr'.le κ)))
  rw [mul_assoc,← Real.rpow_add hr',sub_add_cancel,mul_comm]

end ApproximationCaps
end FengWangKac.Boltzmann.Continuation.Viscosity
