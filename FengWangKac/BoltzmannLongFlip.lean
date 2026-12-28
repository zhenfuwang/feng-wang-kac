import FengWangKac.BoltzmannLongSymmetry

/-! # Invariance of entropy dissipation under reversal of the outgoing direction -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

def flipDirection (x : Event) : Event := (x.1,-x.2)

theorem flip_preserving : MeasurePreserving flipDirection events events :=
  (MeasurePreserving.id (volume : Measure Pair)).prod antipodal

theorem flip_rate (b : Angular) (γ : ℝ) (x : Event) :
    full (unfolded b) γ x = (1/2:ℝ)*(full b γ x + full b γ (flipDirection x)) := by
  rcases x with ⟨p,σ⟩
  by_cases hp : speed p = 0
  · simp [full,isotropic,flipDirection,hp]
  rw [flipDirection,full_eq hp,full_eq hp,full_eq hp]
  change speed p ^ γ * symmetric b (dot (incoming p) σ) =
    (1/2:ℝ) * (speed p ^ γ * b (dot (incoming p) σ) + speed p ^ γ * b (dot (incoming p) (-σ)))
  rw [symmetric,dot_flip]
  ring

theorem flip_law (b : Angular) (γ : ℝ) {F : Event → ℝ}
    (hi : Integrable F (full b γ).law) (he : ∀ x, F (flipDirection x) = F x) :
    Integrable F (full (unfolded b) γ).law ∧
      (∫ x, F x ∂(full (unfolded b) γ).law) = ∫ x, F x ∂(full b γ).law := by
  let H := fun x => full b γ x * F x
  have hj : Integrable H events := (full b γ).pair.law_integrable.mp hi
  have hk := flip_preserving.integrable_comp_of_integrable hj
  have heq : (fun x => full (unfolded b) γ x * F x) =
      fun x => (1/2:ℝ)*(H x + (H ∘ flipDirection) x) := by
    funext x
    rw [flip_rate,Function.comp_apply]
    unfold H
    rw [he]
    ring
  constructor
  · apply (full (unfolded b) γ).pair.law_integrable.mpr
    change Integrable (fun x => full (unfolded b) γ x * F x) events
    rw [heq]
    exact (hj.add hk).const_mul _
  refine ((full (unfolded b) γ).pair.law_integral F).trans
    (Eq.trans ?_ ((full b γ).pair.law_integral F).symm)
  change (∫ x, full (unfolded b) γ x * F x ∂events) = ∫ x, H x ∂events
  rw [heq,integral_const_mul,integral_add hj hk]
  have hh : (∫ x, (H ∘ flipDirection) x ∂events) = ∫ x, H x ∂events :=
    integral_preserving flip_preserving hj.aestronglyMeasurable
  rw [hh]
  ring

theorem flip_dissipation (f : Velocity → ℝ) (x : Event) :
    dissipationDensity f (flipDirection x) = dissipationDensity f x := by
  have he : after (flipDirection x) = (after x).swap := outgoing_flip _ _
  have hh (p : Pair) : product f f p.swap = product f f p := mul_comm _ _
  rw [dissipationDensity,dissipationDensity,he,hh]
  rfl

theorem unfolded_dissipation (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) :
    Integrable (dissipationDensity f) (full (unfolded b) γ).law ∧
      dissipationRate (unfolded b) γ f = dissipationRate b γ f := by
  have hh := flip_law b γ (full_dissipation hf hb hγ).1 (flip_dissipation f)
  exact ⟨hh.1,by rw [dissipationRate,dissipationRate,hh.2]⟩

end LongTime

end FengWangKac.Boltzmann
