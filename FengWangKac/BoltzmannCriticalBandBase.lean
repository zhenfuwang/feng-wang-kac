import FengWangKac.BoltzmannCriticalBandMoment

/-! # Starting the iteration using a single spatial moment -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior

theorem base (hl : S.Limit φ u) (hk : 0 < κ) (hθ : 0 < θ) (m d : ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ t ≥ (0:ℝ), ∀ y, bracket y = ρ^(-θ) →
      Base (u t) κ (ρ^m) (ρ^d) y := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((m+d*κ)/θ))
  have h₁ : 0 < (n:ℝ) := (le_max_left _ _).trans_lt hn
  have hn' : 0 < n := by exact_mod_cast h₁
  obtain ⟨M,hM,hm⟩ := hl.moment n hn'
  have h₂ := (div_lt_iff₀ hθ).mp ((le_max_right _ _).trans_lt hn)
  have h₃ := ((Power.const (2^n*(2^n*M))).mul (Power.base (θ*(n:ℝ)))).small
    (δ := m + d*κ) (by linarith)
  filter_upwards [self_mem_nhdsWithin,h₃.unit] with ρ hr hh
  have hρ := mem_Ioi.mp hr
  intro t ht y hy x hx a ha
  have ha' := (Real.rpow_pos_of_pos hρ d).trans_le ha.1
  refine (moment (hl.density t ht) ⟨ha',ha.2⟩ (hm t ht) hx hρ hy).trans (hh.trans ?_)
  rw [Real.rpow_add hρ,Real.rpow_mul hρ.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ha.1 hk.le) (by positivity)

theorem Base.start (h : Base f κ ε r₀ y) (hm : Mass f κ M)
    (hw : Parameters n κ ν₀ N H C G c₀ P Y δ d ε R K A L Q)
    (hn : 1 ≤ n) (hk : 0 < κ) (hp : M ≤ P) (hr₀ : 0 < r₀)
    (hq : Q*(R*(R*r₀)) ≤ 1) (hr : r ∈ Icc r₀ (R*r₀)) :
    maximum n (Q*r) r y f ≤ ε*r^κ := by
  have hr' := hr₀.trans_le hr.1
  have hR := hw.geometry.radius
  have hQ := hw.geometry.wide
  have hq' := zero_lt_one.trans_le hQ
  have ha := mul_pos hq' hr'
  have hv := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hr.2 (zero_le_one.trans hR)) hq'.le).trans hq
  have hu : r ≤ 1 := (le_mul_of_one_le_left hr'.le (one_le_mul_of_one_le_of_one_le hQ hR)).trans
    (by rw [mul_assoc]; exact hv)
  obtain ⟨x,hx⟩ := peak_exists hm.density ha hr' hn y
  rw [hx.eq]
  by_contra! hz
  have hx' := hw.position hm.density hr' (hm.envelope hk hr' hR hp x) hz.le
  exact hz.not_ge ((focused_le hm.density ha _ _ _ _).trans
    (h x (hx'.trans hv) r ⟨hr.1,hu⟩))

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
