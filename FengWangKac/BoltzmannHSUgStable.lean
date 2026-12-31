import FengWangKac.BoltzmannHSUgCollision

/-! # A class of curves stable under the noncutoff collision operator -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
def Uniform (I : Set ℝ) (u : ℝ → Velocity → ℝ) :=
  ∀ k d, ∃ M ≥ 0, ∀ t ∈ I, Shape k d M (u t)

def Lipschitz (I : Set ℝ) (u : ℝ → Velocity → ℝ) :=
  ∀ k d, ∃ M ≥ 0, ∀ s ∈ I, ∀ t ∈ I, Shape k d (M * |t-s|) (u t-u s)

structure Stable (I : Set ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  estimates : Uniform I u
  variation : Lipschitz I u

def Evolves (I : Set ℝ) (u u' : ℝ → Velocity → ℝ) :=
  ∀ t ∈ I, ∀ v, HasDerivWithinAt (fun s => u s v) (u' t v) I t

def op (b : Angular) (γ : ℝ) (u w : ℝ → Velocity → ℝ) (t : ℝ) :=
  collision (full b γ) (u t) (w t)

theorem Stable.add (h : Stable I u) (g : Stable I w₁) : Stable I (u+w₁) := by
  constructor
  · intro k d
    obtain ⟨L,hL,hl⟩ := h.estimates k d
    obtain ⟨M,hM,hm⟩ := g.estimates k d
    exact ⟨L+M,by positivity,fun t ht => (hl t ht).add (hm t ht)⟩
  intro k d
  obtain ⟨L,hL,hl⟩ := h.variation k d
  obtain ⟨M,hM,hm⟩ := g.variation k d
  refine ⟨L+M,by positivity,fun s hs t ht => ?_⟩
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
  exact (hl s hs t ht).add (hm s hs t ht)

theorem Uniform.op (h : Uniform I u) (g : Uniform I w₁) (hb : b.Folded)
    (hγ : VerySoft γ) : Uniform I (op b γ u w₁) := by
  intro k d
  obtain ⟨L,hL,hl⟩ := h (2*(k+4)) (d+2)
  obtain ⟨M,hM,hm⟩ := g (2*(k+4)) (d+2)
  refine ⟨_,mul_nonneg (mul_nonneg hL hM) (fee_nonneg b γ (k+4) d),fun t ht => ?_⟩
  exact ((hl t ht).bilinear (hm t ht) hb hγ (by omega)).mono (by omega) le_rfl le_rfl

theorem Stable.op (h : Stable I u) (g : Stable I w₁) (hb : b.Folded)
    (hγ : VerySoft γ) : Stable I (op b γ u w₁) := by
  refine ⟨h.estimates.op g.estimates hb hγ,?_⟩
  intro k d
  obtain ⟨L,hL,hl⟩ := h.estimates (2*(k+4)) (d+2)
  obtain ⟨M,hM,hm⟩ := g.estimates (2*(k+4)) (d+2)
  obtain ⟨A,hA,ha⟩ := h.variation (2*(k+4)) (d+2)
  obtain ⟨B,hB,hb'⟩ := g.variation (2*(k+4)) (d+2)
  have hp := fee_nonneg b γ (k+4) d
  refine ⟨(A*M+L*B)*fee b γ (k+4) d,by positivity,fun s hs t ht => ?_⟩
  have hd : 2 ≤ d+2 := by omega
  have hk : 4 ≤ k+4 := by omega
  have hh := ((hl t ht).mono le_rfl hd le_rfl).gap ((hl s hs).mono le_rfl hd le_rfl)
    ((hm t ht).mono le_rfl hd le_rfl) ((hm s hs).mono le_rfl hd le_rfl) hb hγ hk
    ((ha s hs t ht).mono le_rfl hd le_rfl) ((hb' s hs t ht).mono le_rfl hd le_rfl)
  unfold Spacetime.op
  rw [hh]
  have hi := ((ha s hs t ht).bilinear (hm t ht) hb hγ hk).add
    ((hl s hs).bilinear (hb' s hs t ht) hb hγ hk)
  exact hi.mono (by omega) le_rfl (le_of_eq (by ring))

end Appendix.ClassicalUpgrade.HigherOrder.Spacetime
end FengWangKac.Boltzmann
