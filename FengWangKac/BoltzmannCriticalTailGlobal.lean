import FengWangKac.BoltzmannCriticalTailExterior
import FengWangKac.BoltzmannLeftPeakGlobal

/-! # Critical distribution tests for classical continuation and uniform entropic chaos -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTail
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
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

/-- The upper limit on U only involves an arbitrarily small positive power. -/
def LocalTest (u : ℝ → Velocity → ℝ) (T P a δ : ℝ) : Prop :=
  ∃ ε > (0:ℝ), ∀ᶠ M : ℝ in atTop, ∀ t ∈ Ioo (T-M^(-a)) T, ∀ U ∈ Ico 1 (M^ε),
    volume.real (region M U (u t)) ≤ δ*U^(-(3*P))*M^(-P)

theorem local_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (ht : 0 < T) (ha : 0 < a) (hδ : 0 < δ) :
    LocalTest u T P a δ ↔ Light u T P a δ := by
  constructor
  · rintro ⟨ε,hε,hh⟩
    have hw := (tendsto_rpow_neg_atTop ha).eventually (gt_mem_nhds ht)
    filter_upwards [hh,hw,remote_volume hl hb P hδ hε] with M hm hw' hr
    intro t h₁ U hu
    rcases lt_or_ge U (M^ε) with h|h
    · exact hm t h₁ U ⟨hu,h⟩
    exact hr t ((sub_nonneg.mpr hw'.le).trans h₁.1.le) U h
  intro hh
  exact ⟨1,one_pos,hh.mono fun M h t h₁ U hu => h t h₁ U hu.1⟩

def Detects (u : ℝ → Velocity → ℝ) (P a δ : ℝ) : Prop :=
  ∀ T > (0:ℝ), LocalTest u T P a δ ↔ LocallyBounded u T

theorem detection (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3)
    (ha : 0 < a) (hu : a*(P-1)/2 < P*ν₀/3) :
    ∃ δ > (0:ℝ), Detects u P a δ := by
  obtain ⟨δ,hδ,h⟩ := volume_criterion hl hb hc hP he ha hu
  exact ⟨δ,hδ,fun T ht => (local_iff hl hb ht ha hδ).trans (h T ht)⟩

theorem Detects.global_iff (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hh : Detects u P a δ) :
    (∀ T > (0:ℝ), LocalTest u T P a δ) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C A L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  rw [← LeftPeak.global_iff hl hf hb hg hd hc]
  constructor
  · intro h t ht
    exact LeftPeak.regular ((hh t ht).mp (h t ht)) _
  intro h t ht
  exact (hh t ht).mpr (not_not.mp ((LeftPeak.type_iff hl hb hc ht).not.mp (h t ht)))

theorem Detects.uniform_chaos (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hh : Detects u P a δ)
    (h : ∀ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) →
      LocalTest u T P a δ) :
    UniformChaos (particles hf.slice hb.folded S.soft) u :=
  LeftPeak.uniform_chaos hl hf hb hg hd hc (fun t ht he =>
    LeftPeak.regular ((hh t ht).mp (h t ht he)) _)

theorem failure (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded S.soft) u) :
    ∃ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) ∧
      ∀ P a : ℝ, 0 < P → P*(3+γ+ν₀) = 3 → 0 < a → a*(P-1)/2 < P*ν₀/3 →
      ∃ δ > (0:ℝ), ∀ ε > (0:ℝ), ∃ᶠ M : ℝ in atTop, ∃ t ∈ Ioo (T-M^(-a)) T, ∃ U ∈ Ico 1 (M^ε),
        δ*U^(-(3*P))*M^(-P) < volume.real (region M U (u t)) := by
  obtain ⟨T,hT,hs,_,hp,_⟩ := LeftPeak.loss_of_chaos hl hf hb hg hd hc hn
  refine ⟨T,hT,hp,fun _ _ hP he ha hu => ?_⟩
  obtain ⟨δ,hδ,hh⟩ := detection hl hb hc hP he ha hu
  have hz := (hh T hT).not.mpr ((LeftPeak.type_iff hl hb hc hT).mp hs)
  unfold LocalTest at hz
  push_neg at hz
  refine ⟨δ,hδ,fun ε hε => ?_⟩
  by_contra h
  rw [not_frequently] at h
  apply hz ε hε
  filter_upwards [h] with M hm
  push_neg at hm
  exact hm

end CriticalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
