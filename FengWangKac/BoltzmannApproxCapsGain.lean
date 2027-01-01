import FengWangKac.BoltzmannApproxCapsWindow
import FengWangKac.BoltzmannApproxCapsIteration

/-! # Improved cap growth on regularization windows under truncated growth control -/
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

theorem gain (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hK : 1 ≤ K) (hm : -γ < m)
    (hj : j ∈ Ioo (-γ) 3) (hd : 0 < d) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i, share S i ∈ Ioc (0:ℝ) (1/2) →
      ∀ T ≥ d, (∀ t ∈ Icc (T-d) T, Growth (S.path i t) a K m) →
        Growth (S.path i T) 0 (a^j)⁻¹ j := by
  let κ := -γ
  have hk : 0 < κ := by unfold κ; linarith [S.soft.2]
  obtain ⟨c₀,h₀,hF⟩ := common_ball S hb
  obtain ⟨β₁,ν₁,l₁,D₁,hb₁,hu₁⟩ := S.angular 0
  obtain ⟨U₁⟩ := estimates hb hu (by linarith [hb.exponent.1] : -(γ+ν₀) ≤ -γ) hk hj h₀
  obtain ⟨U₂⟩ := estimates hb₁ hu₁ (by linarith [hb₁.exponent.1] : -(γ+ν₁) ≤ -γ) hk hj h₀
  obtain ⟨n,hn⟩ := exists_nat_gt (max (j/U₁.orders.η) (j/U₂.orders.η))
  obtain ⟨hn₁,hn₂⟩ := max_lt_iff.mp hn
  have hn' : 0 < n := by
    exact_mod_cast (lt_trans (div_pos (hk.trans hj.1) U₁.orders.position) hn₁)
  have hy : j ≤ U₁.orders.η*n := by
    rw [mul_comm]
    exact ((div_lt_iff₀ U₁.orders.position).mp hn₁).le
  have hy' : j ≤ U₂.orders.η*n := by
    rw [mul_comm]
    exact ((div_lt_iff₀ U₂.orders.position).mp hn₂).le
  let P := CapMass.budget K m κ
  obtain ⟨r₀,hr,hr'⟩ := resolution U₁ U₂ P hd
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
    light S hk hm K n (Real.rpow_pos_of_pos hr.1 j)] with a ha h i hi T hT hcap
  have ht : T-d ≤ T-d*a^ν₀ := sub_le_sub_left
    (mul_le_of_le_one_right hd.le (Real.rpow_le_one ha.1.le ha.2 hb.exponent.1.le)) _
  have ht₀ := (sub_nonneg.mpr hT).trans ht
  have hw : CapMass.Window (S.path i) T κ ν₀ a P d (r₀^j) n := by
    intro t h'
    have ht' := ht₀.trans h'.1
    have hg := hcap t ⟨ht.trans h'.1,h'.2⟩
    exact ⟨hg.exterior (S.densities i ht') hK hk hm ha.1 ha.2 le_rfl,h i t ht' hg⟩
  have hh := all_scales hi hk hj.1 ha (hF i) hn' hy hy' hd ht₀ hw hr le_rfl hr'
  have h₀ := ha.1
  exact scale_growth (S.densities i (hd.le.trans hT)) ha hk hj.1
    (hh T (right_mem_Icc.mpr (sub_le_self _ (by positivity))))

end ApproximationCaps
end FengWangKac.Boltzmann.Continuation.Viscosity
