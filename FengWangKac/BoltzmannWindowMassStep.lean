import FengWangKac.BoltzmannWindowMassSetup

/-! # Descent and terminal improvement past the critical exponent -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace WindowMass
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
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
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}

namespace Setup
variable (D₂ : Setup b u γ ν₀ l κ j Q R C η δ T H h U X r)
include D₂

theorem step (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hM : 0 < M) (h₀ : Stage u T H h ν₀ η X Q (M/2)) :
    Stage u T H h ν₀ η X Q M := by
  intro t ht hτ
  have hx := one_pos.trans_le D₂.level
  have hη := D₂.params.level
  have hg := (gap hM D₂.order D₂.exponent hη D₂.delay T).trans_le hτ
  rcases le_total M U with hm|hm
  · exact D₂.initial hl ht.1 hM hm
  let s := edge T H h ν₀ η (M/2)
  have hs : 0 ≤ s := D₂.start _ hm
  have hs' : s ∈ Ico (0:ℝ) T := ⟨hs,hg.trans ht.2⟩
  have hc := D₂.params.positive
  have hi := (tail_mono (hl.density s hs) (half_pos hM) (half_le_self hM.le)).trans
    ((h₀ s hs' le_rfl).trans (lag hM D₂.order D₂.exponent hη hc hx D₂.lag_eq hτ))
  have hp := b.second_pos
  have hd := rad_pos hη hM h
  by_contra! he
  obtain ⟨y,hy,he',hv⟩ := descent hl hs hg.le hM (by positivity) (by positivity) hi he
  have hy' : y ∈ Ico (0:ℝ) T := ⟨hs.trans hy.1.le,hy.2.trans_lt ht.2⟩
  obtain ⟨hr,h₁⟩ := le_min_iff.mp (D₂.range M hm)
  have hn := D₂.params.steep hl hb hy'.1 (D₂.reserve _ hy'.1) D₂.radius ⟨hd,h₁⟩ hr
    (D₂.control hm ⟨hy.1,hy'.2⟩) hM (rad_level hη hM D₂.order D₂.index)
    (D₂.outer _ hm) hx (h₀ y hy' hy.1.le) he'
  exact hn.not_ge hv

theorem iterate (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (i : ℕ) :
    ∀ M > (0:ℝ), M ≤ 2^i → Stage u T H h ν₀ η X Q M := by
  induction i with
  | zero =>
    intro M hM hu t ht _
    rw [pow_zero] at hu
    exact D₂.initial hl ht.1 hM (hu.trans D₂.base)
  | succ i ih =>
    intro M hM hu
    rw [pow_succ] at hu
    exact D₂.step hl hb hM (ih _ (half_pos hM) ((div_le_iff₀ zero_lt_two).mpr hu))

theorem terminal (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (ht : 0 < T) :
    Decay (u T) Q X := by
  intro M hM
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 2)
  have hz := D₂.iterate hl hb i M hM hi.le
  let s := max 0 (edge T H h ν₀ η M)
  have hs : 0 ≤ s := le_max_left _ _
  have he := D₂.delay
  have hd := rad_pos D₂.params.level hM h
  have hs' : s < T := max_lt ht (sub_lt_self _ (by positivity))
  have hc : ContinuousOn (fun t => tail M (u t)) (Icc s T) :=
    continuity hl hs hM (Z := fun _ => M) continuousOn_const fun _ _ => le_rfl
  have hw : T ∈ closure (Ico s T) := by rw [closure_Ico hs'.ne]; exact right_mem_Icc.mpr hs'.le
  haveI : (𝓝[Ico s T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw
  have hu := (hc T (right_mem_Icc.mpr hs'.le)).mono Ico_subset_Icc_self
  refine le_of_tendsto hu ?_
  filter_upwards [self_mem_nhdsWithin] with t hy
  exact hz t ⟨hs.trans hy.1,hy.2⟩ ((le_max_right _ _).trans hy.1)

end Setup

end WindowMass
end FengWangKac.Boltzmann.Continuation.Viscosity
