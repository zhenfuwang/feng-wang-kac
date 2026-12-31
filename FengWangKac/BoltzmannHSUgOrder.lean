import FengWangKac.BoltzmannHSUgJets

/-! # Iterated time derivatives and commutation with spatial differentiation -/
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
theorem Evolves.spatial (h : Evolves I u u') (hi : Convex ℝ I)
    (hu : Stable I u) (hv : Stable I u') (hx : ‖x‖ ≤ 1) :
    Evolves I (spatial x u) (spatial x u') := by
  obtain ⟨M,hM,hm⟩ := h.taylor hi hv.variation 0 2
  intro s hs v
  refine from_quadratic (M := M) ?_
  intro t ht
  have he := ((hm s hs t ht).component hx).size.bound v
  have h₁ := hu.estimates.diff ht
  have h₂ := hu.estimates.diff hs
  have h₃ := hv.estimates.diff hs
  rw [along,remainder,fderiv_sub ((h₁.sub h₂) _) ((h₃.const_smul (t-s)) _),
    fderiv_sub (h₁ _) (h₂ _),fderiv_const_smul (h₃ _)] at he
  exact he

/-- Every time derivative through order n is a Lipschitz curve in all
weighted finite-difference bounds. -/
def Order (I : Set ℝ) (u : ℝ → Velocity → ℝ) : ℕ → Prop
  | 0 => Stable I u
  | n+1 => Stable I u ∧ ∃ u', Evolves I u u' ∧ Order I u' n

theorem Order.stable (h : Order I u n) : Stable I u := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Order.spatial (h : Order I u n) (hi : Convex ℝ I) (hx : ‖x‖ ≤ 1) :
    Order I (spatial x u) n := by
  induction n generalizing u with
  | zero => exact h.stable.spatial hx
  | succ n ih =>
    obtain ⟨hu,u',hh,h'⟩ := h
    exact ⟨hu.spatial hx,_,hh.spatial hi hu h'.stable hx,ih h'⟩

theorem Order.add (h : Order I u n) (g : Order I w₁ n) :
    Order I (u+w₁) n := by
  induction n generalizing u w₁ with
  | zero => exact h.stable.add g.stable
  | succ n ih =>
    obtain ⟨hu,u',hh,h'⟩ := h
    obtain ⟨hw,w₂,hg,g'⟩ := g
    exact ⟨hu.add hw,_,hh.add hg,ih h' g'⟩

theorem Order.lower (h : Order I u (n+1)) : Order I u n := by
  induction n generalizing u with
  | zero => exact h.stable
  | succ n ih =>
    obtain ⟨hu,u',hh,h'⟩ := h
    exact ⟨hu,u',hh,ih h'⟩

theorem Order.op (h : Order I u n) (g : Order I w₁ n) (hi : Convex ℝ I)
    (hb : b.Folded) (hγ : VerySoft γ) : Order I (op b γ u w₁) n := by
  induction n generalizing u w₁ with
  | zero => exact h.stable.op g.stable hb hγ
  | succ n ih =>
    have hu' := h.lower
    have hw' := g.lower
    obtain ⟨hu,u',hh,h'⟩ := h
    obtain ⟨hw,w₂,hg,g'⟩ := g
    exact ⟨hu.op hw hb hγ,_,hh.op hg hi hu h'.stable hw g'.stable hb hγ,
      (ih h' hw').add (ih hu' g')⟩

theorem equation (h : Evolves I u (op b γ u u)) (hu : Uniform I u)
    (hi : Convex ℝ I) (hb : b.Folded) (hγ : VerySoft γ) (n : ℕ) : Order I u n := by
  have hs : Stable I u := ⟨hu,h.variation hi (hu.op hu hb hγ)⟩
  induction n with
  | zero => exact hs
  | succ n ih => exact ⟨hs,_,h,ih.op ih hi hb hγ⟩

end Appendix.ClassicalUpgrade.HigherOrder.Spacetime
end FengWangKac.Boltzmann
