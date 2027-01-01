import FengWangKac.BoltzmannLossWindowLarge

/-! # Concentration of the endpoint weak norm on a time interval of comparable length -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LossWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open HighTail (Weak)

def events (u : ℝ → Velocity → ℝ) (U T p₀ A C R : ℝ) :=
  Ioo U T ∩ {s | ∃ M : ℝ, C*R^(1/A) < M ∧
    threshold p₀*R^p₀ < M^p₀*volume.real {v | M < u s v}}

theorem intervals (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (ht : 0 < T) (hs : ¬ LocallyBounded u T)
    (hq : 3 ≤ Q) (hQ : 3 < Q*(3+γ+ν₀)) (ha : 0 < BalanceTail.exponent γ Q)
    (hk : Prices γ Q (Fisher.information f) K)
    (hp : 2 ≤ p₀) (he : p₀*(3+γ) = 3) :
    ∀ U < T, ∀ C > (0:ℝ), ∃ᶠ R : ℝ in atTop,
      ∃ t ∈ Ico (T-1/R) T,
        Icc (t-length b γ Q K 1/R) t ⊆ events u U T p₀ (-γ-2) C R := by
  let c := length b γ Q K 1
  intro U hu C hC
  have hd := detect hl hb hc ht hs hq hQ ha hk one_pos hC
  have ht' : Tendsto (fun R : ℝ => (1+c)/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply (hd.and_eventually (ht'.eventually (gt_mem_nhds (sub_pos.mpr hu)))).mono
  rintro R ⟨⟨M,hM,X,hX,hr,hg,hl'⟩,hu'⟩
  obtain ⟨t,ht',hn,h⟩ := hl'.endpoint hl hp he (one_pos.trans_le hX) hM hr
  refine ⟨t,ht',?_⟩
  intro s hs
  have h₀ := hn.trans hs.1
  rw [add_div] at hu'
  have hw := h s hs
  unfold HighTail.Weak at hw
  push Not at hw
  obtain ⟨L,hL,hz⟩ := hw
  refine ⟨⟨by linarith only [hu',ht'.1,hs.1],hs.2.trans_lt ht'.2⟩,L,hg.trans_le hL,?_⟩
  rw [← HighTail.size_volume (hl.density s h₀)]
  exact hz

theorem lower (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (ht : 0 < T) (hs : ¬ LocallyBounded u T)
    (hq : 3 ≤ Q) (hQ : 3 < Q*(3+γ+ν₀)) (ha : 0 < BalanceTail.exponent γ Q)
    (hk : Prices γ Q (Fisher.information f) K)
    (hp : 2 ≤ p₀) (he : p₀*(3+γ) = 3) :
    ∀ U < T, ∀ C > (0:ℝ), ∃ᶠ R : ℝ in atTop,
      length b γ Q K 1 ≤ R*volume.real (events u U T p₀ (-γ-2) C R) := by
  intro U hu C hC
  have hc' := length_pos b ha hk.positive one_pos
  have hh := intervals hl hb hc ht hs hq hQ ha hk hp he
  apply ((hh U hu C hC).and_eventually (eventually_gt_atTop 0)).mono
  rintro R ⟨⟨t,_,h⟩,hr⟩
  have hz := measureReal_mono (μ := volume) h
    (measure_ne_top_of_subset inter_subset_left measure_Ioo_lt_top.ne)
  rw [Real.volume_real_Icc_of_le (sub_le_self _ (by positivity)),sub_sub_cancel] at hz
  exact (div_le_iff₀' hr).mp hz

end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
