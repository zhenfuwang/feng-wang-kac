import FengWangKac.BoltzmannHSEbsSlab

/-! # Mean bounds on the two distant translation errors -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical
theorem reverse_meas (x : Velocity) (r : ℝ) :
    Measurable (fun p : Pair => reverseWeight x p.1 p.2 r) := by
  have hm := measurable_subtype_coe.comp (measurable_incoming.comp
    (show Measurable (fun p : Pair => (p.1,x)) from measurable_fst.prodMk measurable_const))
  have he : MeasurableSet {p : Pair | p.2 ∈ outside x p.1 r} :=
    measurableSet_le ((show Continuous (fun q : Pair => ⟪q.1,q.2⟫_ℝ) by fun_prop).measurable.comp
      (hm.prodMk (measurable_snd.sub_const x))).abs measurable_const
  change Measurable (fun p : Pair => √r +
    {q : Pair | q.2 ∈ outside x q.1 r}.indicator (fun _ => (16:ℝ)) p)
  exact measurable_const.add (measurable_const.indicator he)

theorem direct_meas (x : Velocity) (r : ℝ) :
    Measurable (fun p : Pair => directWeight x p.1 p.2 r) := by
  have hm := measurable_subtype_coe.comp (measurable_incoming.comp
    (show Measurable (fun p : Pair => (x,p.2)) from measurable_const.prodMk measurable_snd))
  have he : MeasurableSet {p : Pair | p.1 ∈ sheet x p.2 r} :=
    measurableSet_le ((show Continuous (fun q : Pair => ⟪q.1,q.2⟫_ℝ) by fun_prop).measurable.comp
      (hm.prodMk (measurable_fst.sub_const x))).abs measurable_const
  change Measurable ({q : Pair | q.1 ∈ sheet x q.2 r}.indicator (fun _ => (16:ℝ)))
  exact measurable_const.indicator he

def reverseError (x : Velocity) (r : ℝ) (f : Velocity → ℝ) (h : Velocity) (p : Pair) :=
  increment f h p.1 * (f p.2 * reverseWeight x p.1 p.2 r)

def directError (x : Velocity) (r : ℝ) (f : Velocity → ℝ) (h : Velocity) (p : Pair) :=
  increment f h p.2 * (f (p.1+h) * directWeight x p.1 p.2 r)

theorem reverseError_nn (hf : Density f) (x : Velocity) (r : ℝ) (h : Velocity) (p : Pair) :
    0 ≤ reverseError x r f h p :=
  mul_nonneg (increment_nn _ _ _) (mul_nonneg (hf.nonneg _) (reverseWeight_nn _ _ _ _))

theorem directError_nn (hf : Density f) (x : Velocity) (r : ℝ) (h : Velocity) (p : Pair) :
    0 ≤ directError x r f h p :=
  mul_nonneg (increment_nn _ _ _) (mul_nonneg (hf.nonneg _) (directWeight_nn _ _ _ _))

theorem reverseError_expected (hs : Stock f ν₀ X B P M δ)
    (hr : 0 < r) (hh : ‖h‖ ≤ r) (x : Velocity) :
    Expected volume (reverseError x r f h) ((√r+16*(B*(16*√r)))*(r*M)) := by
  have hm : Measurable (reverseError x r f h) :=
    ((increment_meas hs.basic h).comp measurable_fst).mul
      ((hs.basic.measurable.comp measurable_snd).mul (reverse_meas x r))
  have hB := hs.one
  refine Fisher.Temporal.joint hm (reverseError_nn hs.basic x r h)
    ((hs.increment_expected hh).scale (by positivity)) ?_
  filter_upwards with v
  exact ((hs.reverse_expected hr x v).scale (increment_nn f h v)).trans (mul_comm _ _).le

theorem directError_expected (hs : Stock f ν₀ X B P M δ)
    (hr : 0 < r) (hh : ‖h‖ ≤ r) (x : Velocity) :
    Expected volume (directError x r f h) ((16*(B*(16*r)))*(r*M)) := by
  have hm : Measurable (directError x r f h) :=
    ((increment_meas hs.basic h).comp measurable_snd).mul
      ((hs.basic.measurable.comp (measurable_fst.add_const h)).mul (direct_meas x r))
  have hB := hs.one
  have ht := Fisher.Temporal.joint (hm.comp measurable_swap)
    (fun p => directError_nn hs.basic x r h p.swap)
    ((hs.increment_expected hh).scale (show 0 ≤ 16*(B*(16*r)) by positivity))
    (ae_of_all _ fun w =>
      ((shifted_slab hs hr x w h).scale (increment_nn f h w)).trans (mul_comm _ _).le)
  exact Fisher.Temporal.reverse ht

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
