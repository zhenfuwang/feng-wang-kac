import FengWangKac.BoltzmannCapMassExclusion

/-! # A power improvement of the mass exponent implies all weighted critical traces -/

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
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}

theorem Growth.light (hl : S.Limit φ u) (ht : 0 ≤ t)
    (h : Growth (u t) 0 K m) (hk : 0 < κ) (hm : κ < m)
    (n : ℕ) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Kato.Light (u t) r κ ε n := by
  let z := (m-κ)/(n+1)
  have hz : 0 < z := div_pos (sub_pos.mpr hm) (by positivity)
  have hz' : 0 < m-z*n-κ := by
    have he : z*((n:ℝ)+1) = m-κ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨j,hj⟩ := exists_nat_gt (κ/z)
  have hj' := (div_lt_iff₀ hz).mp hj
  have hj₀ : 0 < j := by exact_mod_cast (lt_trans (div_pos hk hz) hj)
  obtain ⟨M,hM,h₁⟩ := hl.moment (j+n) (by omega)
  have hd := hl.density t ht
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,small_cost hz' hε K,
    small_cost (sub_pos.mpr hj') hε (3^(j+n)*M)] with r hr h₂ h₃
  intro x
  have hr' := hr.1
  by_cases hx : 1+‖x‖ ≤ r^(-z)
  · refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hx n)
      ((sample_peak hd hr' x).trans (h _ hr' hr'.le hr.2))
      (cap_nonneg hd _ _) (by positivity)).trans ?_
    rw [← Real.rpow_mul_natCast hr'.le]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hr'.le κ))
    rw [mul_left_comm,← Real.rpow_add hr',mul_assoc,← Real.rpow_add hr']
    congr 2
    ring
  have h₄ := position_cost hd hr' hr.2 (h₁ _ ht) x
  rw [pow_add (1+‖x‖),mul_assoc] at h₄
  have h₅ := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.rpow_nonneg hr'.le _) (le_of_not_ge hx) j)
    (mul_nonneg (by positivity) (cap_nonneg hd r x))).trans h₄
  rw [← Real.rpow_mul_natCast hr'.le,neg_mul,mul_comm z,Real.rpow_neg hr'.le,
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr' _)] at h₅
  refine h₅.trans ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hr'.le κ)))
  rw [mul_assoc,← Real.rpow_add hr',sub_add_cancel,mul_comm]

theorem Growth.trace (hl : S.Limit φ u) (ht : 0 ≤ t) (h : Growth (u t) 0 K m)
    (hk : 0 < κ) (hm : κ < m) (n : ℕ) : Kato.Trace (u t) κ n := by
  have h' : Growth (u t) 0 (max K 1) m := fun r hr hr' hu =>
    (h r hr hr' hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hK := le_max_right K (1:ℝ)
  refine ⟨_,(budget_pos hK hm).le,fun ε hε => ?_⟩
  obtain ⟨r,hr,h₁⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
    (h'.light hl ht hk hm n hε)).exists
  refine ⟨r,hr,fun x => ?_,h₁⟩
  have hd := hl.density _ ht
  have hw : Growth (u t) r (max K 1) m := fun _ hs _ => h' _ hs hs.le
  exact ((hw.ball hd hK (hk.trans hm) x).full_cut hd (by linarith) hk hm hr.1 hr.2).le

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
