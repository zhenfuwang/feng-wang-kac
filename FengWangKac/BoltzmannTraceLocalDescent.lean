import FengWangKac.BoltzmannCriticalBandGlobal
import FengWangKac.BoltzmannSuperlevelSpatial

/-! # Downward iteration at one time from a truncated pressure budget -/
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
namespace Single
open Partial
variable {n₂ n₃ n₄ : ℕ}

theorem start (h : Base f κ ε r₀ y) (hf : Density f)
    (hw : Parameters n κ ν₀ N H C G c₀ P Y δ d ε R K A L Q)
    (hn : 1 ≤ n) (hk : 0 < κ) (hp : B ≤ P) (hB : Budget f r κ B) (hr₀ : 0 < r₀)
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
  obtain ⟨x,hx⟩ := peak_exists hf ha hr' hn y
  rw [hx.eq]
  by_contra! hz
  have hx' := hw.position hf hr' ((hB.cap hf hk hr' le_rfl x).trans (mul_le_mul_of_nonneg_right (hp.trans
    (le_mul_of_one_le_right ((pressure_nn hf _ _ x).trans ((hB x).trans hp))
      (Real.one_le_rpow hR hk.le))) (by positivity))) hz.le
  exact hz.not_ge ((focused_le hf ha _ _ _ _).trans
    (h x (hx'.trans hv) r ⟨hr.1,hu⟩))

theorem descend (h : RadiusStep f y n κ B ε Q R r₀)
    (hf : Density f) (hw : Parameters n κ ν₀ N H C G c₀ P Y δ d ε R K A L Q)
    (hn : 1 ≤ n) (hk : 0 < κ) (hp : B ≤ P) (hr₀ : 0 < r₀)
    (hq : Q*(R*(R*r₀)) ≤ 1) (hb : Base f κ ε r₀ y)
    (hr : r ∈ Ioc (0:ℝ) 1) (hB : Budget f r κ B) :
    sample (CapMass.cap r) f y ≤ ε*r^κ := by
  have hR := hw.geometry.radius
  have hQ := hw.geometry.wide
  have hq' := zero_lt_one.trans_le hQ
  rcases le_total r₀ r with h'|h'
  · exact hb _ (by simp) _ ⟨h',hr.2⟩
  have hr' := hr.1
  have hc := centered hf (mul_pos hq' hr') hr' hn y
  refine hc.trans ?_
  have hstep : ∀ i : ℕ, ∀ a ∈ Ioc (0:ℝ) (R*r₀), r₀ ≤ R^i*a →
      Budget f a κ B → maximum n (Q*a) a y f ≤ ε*a^κ := by
    intro i
    induction i with
    | zero =>
      intro a ha hi hB'
      rw [pow_zero,one_mul] at hi
      exact start hb hf hw hn hk hp hB' hr₀ hq ⟨hi,ha.2⟩
    | succ i ih =>
      intro a ha hi hB'
      rcases le_total r₀ a with h₁|h₁
      · exact start hb hf hw hn hk hp hB' hr₀ hq ⟨h₁,ha.2⟩
      have h₂ := le_mul_of_one_le_left ha.1.le hR
      have h₃ := increase hf hk ha.1 h₂ hB'
      rw [pow_succ,mul_assoc] at hi
      exact h a ⟨ha.1,h₁⟩ h₃ (ih (R*a) ⟨ha.1.trans_le h₂,
        mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hR)⟩ hi h₃)
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (r₀/r) hw.strict
  exact hstep i r ⟨hr.1,h'.trans (le_mul_of_one_le_left hr₀.le hR)⟩
    ((div_le_iff₀ hr.1).mp hi.le) hB

end Single
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
