import FengWangKac.BoltzmannAppendixDissipative

/-! # A sign inequality for the difference of two nonlinear collision terms -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

open Decay

theorem difference (hf : Second k₀ f L) (hg : Second k₀ g M) :
    Second k₀ (f-g) (L+M) := by
  have he (ξ : Velocity) (f g : Velocity → ℝ) : inc ξ (f-g) = inc ξ f - inc ξ g := by
    funext v
    simp only [inc,Pi.sub_apply]
    ring
  refine ⟨hf.continuous.sub hg.continuous,fun v => ?_,fun {ξ} hx v => ?_,fun {ξ η} hx hy v => ?_⟩
  · rw [Pi.sub_apply,add_mul]
    exact (abs_sub _ _).trans (add_le_add (hf.value v) (hg.value v))
  · rw [he,Pi.sub_apply,add_mul,add_mul]
    exact (abs_sub _ _).trans (add_le_add (hf.first hx v) (hg.first hx v))
  rw [he ξ,he η,Pi.sub_apply,add_mul,add_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf.second hx hy v) (hg.second hx hy v))

def MixedBound (W : Rate) (g : Velocity → ℝ) (B : ℝ) :=
  ∀ (h : Velocity → ℝ) (D : ℝ), Second (2*4) h D →
    (∫ v, |collision W g h v|) ≤ B*(∫ v, |h v|)

theorem kato (hb : b.Folded) (hγ : VerySoft γ) (hf : Second (2*4) f L)
    (hg : Second (2*4) g M) (hn : ∀ v, 0 ≤ f v)
    (hm : MixedBound (full b γ) g B) (hp : SignTest (f-g) ψ) :
    (∫ v, ψ v * (collision (full b γ) f f v - collision (full b γ) g g v)) ≤
      B * velocityL1 f g := by
  have hh := difference hf hg
  have hi := hh.collision_int hf hb hγ (fun _ => le_rfl) le_rfl
  have hj := hg.collision_int hh hb hγ (fun _ => le_rfl) le_rfl
  have ht := hi.bdd_mul hp.meas.aestronglyMeasurable ⟨1,hp.bound⟩
  have hs := hj.bdd_mul hp.meas.aestronglyMeasurable ⟨1,hp.bound⟩
  simp_rw [collision_sub hb hγ (W := full b γ) (fun _ => le_rfl) le_rfl hf hg hf hg hh hh,mul_add]
  rw [integral_add ht hs]
  exact (add_le_of_nonpos_left (hp.dissipative hh hf hn hb hγ le_rfl)).trans
    ((integral_mono hs hj.abs (fun v => hp.le v _)).trans (hm _ _ hh))

end Appendix

end FengWangKac.Boltzmann
