import FengWangKac.BoltzmannIntegralLossSmoothing
import FengWangKac.BoltzmannRightPeakGlobal

/-! # The integral criterion for global classical continuation and uniform entropic chaos -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace IntegralLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}

open Partial Partial.Smoothing

theorem global_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ ≤ -2) :
    (∀ T > 0, LeftTest u γ T) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  rw [← CapMass.slice_iff hl hf hb hg hd rfl (by linarith : 2 ≤ -(γ+ν₀))]
  refine forall_congr' fun T => forall_congr' fun ht => ?_
  rw [left_iff hl hb hc ht,regular_height_iff hl hb hc ht]
  constructor
  · rintro ⟨M,_,hm⟩
    exact ⟨M,hm⟩
  rintro ⟨M,hm⟩
  exact ⟨max 0 M,le_max_left _ _,hm.mono fun _ hv => hv.trans (le_max_right _ _)⟩

theorem compact_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ ≤ -2) :
    (∀ T > 0, ∃ Z, Majorant u γ 0 T Z) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  constructor
  · intro h
    exact (global_iff hl hf hb hg hd hc).mp fun T ht => ⟨0,⟨le_rfl,ht⟩,h T ht⟩
  rintro ⟨q,hq,_,ha⟩ T ht
  obtain ⟨B,hB⟩ := (hq T ht).2
  refine majorant_of_bounded hl le_rfl (le_max_left (0:ℝ) B) ?_
  intro y hy
  exact (ha y hy.1.le).mono fun v hv => hv.trans_le
    ((hB y (Ioc_subset_Icc_self hy) v).trans (le_max_right _ _))

theorem chaos (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ ≤ -2)
    (h : ∀ T > 0, LeftTest u γ T) :
    UniformChaos (particles hf.slice hb.folded S.soft) u := by
  obtain ⟨q,_,hq,hq'⟩ := (global_iff hl hf hb hg hd hc).mp h
  apply (CompactChaos.iff_ae hl hf hb S.soft).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp := CompactChaos.point hq.chaos (mem_Ioi.mp ht).le
  have he : (fun n => LongTime.entropyAt (particles hf.slice hb.folded S.soft) u n t) =
      (fun n => LongTime.entropyAt (particles hf.slice hb.folded S.soft) q n t) :=
    funext fun n => tensor_entropy_congr (particles hf.slice hb.folded S.soft n t) (hq' _ (mem_Ioi.mp ht).le)
  unfold CompactChaos.Point
  rw [he]
  exact hp

theorem obstruction (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ ≤ -2)
    (ht : FiniteLife b γ f T) (hs : s ∈ Ico (0:ℝ) T) (Z : ℝ → ℝ) :
    ¬ Majorant u γ s T Z := by
  intro h
  obtain ⟨M,hM,hm⟩ := LeftTest.height (T := T) ⟨s,hs,Z,h⟩ hl hb
  obtain ⟨n,_,hn⟩ := CapMass.critical_obstruction hl hf hb hg hd rfl
    (by linarith : 2 ≤ -(γ+ν₀)) ht
  exact hn ((CapMass.of_bounded (hl.density T ht.1.le) hm hM le_rfl).trace hl ht.1.le
    (by linarith) (by linarith only [S.soft.1,hb.exponent.1]) n)

end IntegralLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
