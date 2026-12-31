import FengWangKac.BoltzmannCappedLossThreshold

/-! # A left-sided continuation criterion with no shared time majorant across scales -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CappedLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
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

open LocalMass LocalMass.Interior LocalMass.Kato
open MassTime (radius_pos radius_one twice)
variable {P₂ : ℕ → ℝ → ℝ} {W₂ : ℕ → ℝ}

open Partial Partial.Smoothing Terminal

def LeftTest (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (T : ℝ) :=
  ∃ s ∈ Ico (0:ℝ) T, ∃ P, Bills u γ s T P ∧ Low b γ P s T

theorem early_height (hl : S.Limit φ u) (ht : FiniteLife b γ f T)
    (hs : s ∈ Ico (0:ℝ) T) : SliceBound.FiniteHeight (u s) := by
  let t := (s+T)/2
  have hp : 0 < t := by unfold t; linarith only [ht.1,hs.1]
  obtain ⟨q,c,M,a,A,L,hi,hq⟩ := (ht.2 t hp).mpr (by unfold t; linarith only [hs.2])
  have hu : s ∈ Icc (0:ℝ) t := ⟨hs.1,by unfold t; linarith only [hs.2]⟩
  exact ⟨|M|,abs_nonneg _,(hl.agreement hq hi hu).mono fun v hv =>
    hv.trans_le (((hq.slice _ hu).bounds.upper_const v).trans (le_abs_self _))⟩

theorem singular_at_lifespan (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ ≤ -2)
    (ht : FiniteLife b γ f T) : T ∈ singular u := by
  refine ⟨ht.1,fun h => ?_⟩
  obtain ⟨M,_,hm⟩ := (regular_height_iff hl hb hc ht.1).mp h
  exact CapMass.unbounded hl hf hb hg hd rfl (by linarith : 2 ≤ -(γ+ν₀)) ht M hm

theorem first_concentration (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ ≤ -2)
    (ht : FiniteLife b γ f T) (hs : s ∈ Ico (0:ℝ) T)
    (h : Bills u γ s T P₂) :
    ∀ K < threshold b γ, ∃ N : ℕ, ∀ n ≥ N, K*n < sumCost P₂ s T n :=
  h.concentration hl hb hc hs (singular_at_lifespan hl hf hb hg hd hc ht)
    (early_height hl ht hs)

theorem of_left (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ ≤ -2)
    (h : ∀ T > 0, LeftTest b γ u T) :
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  rcases lifespan hf hb S.soft with he|⟨T,hT⟩
  · apply (CapMass.slice_iff hl hf hb hg hd rfl (by linarith : 2 ≤ -(γ+ν₀))).mp
    intro T hT
    obtain ⟨q,_,K,_,_,_,hi,hq⟩ := he T hT
    have ht := right_mem_Icc.mpr hT.le
    exact ⟨K,(hl.agreement hq hi ht).mono fun _ hv =>
      hv.trans_le ((hq.slice _ ht).bounds.upper_const _)⟩
  obtain ⟨s,hs,P,hP,K,hK,hh⟩ := h T hT.1
  obtain ⟨N,hN⟩ := first_concentration hl hf hb hg hd hc hT hs hP K hK
  obtain ⟨n,hn,he⟩ := hh N
  exact ((hN n hn).not_ge he).elim

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
