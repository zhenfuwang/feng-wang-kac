import FengWangKac.BoltzmannHSLqLeg

/-! # Weak lower semicontinuity for the jump of the center score -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



def jump (f : Velocity → ℝ) (G : Velocity → Velocity) (x : Event) :=
  parallelScore f G (before x) - parallelScore f G (after x)

def legScale (A : Event → ℝ) (f : Velocity → ℝ) (T : Event → Event) (x : Event) :=
  A x / divisor f (T x)

def route (G : Velocity → Velocity) (T : Event → Event) := leg G ∘ T

theorem legScale_eq (A : Event → ℝ) (f : Velocity → ℝ) (G : Velocity → Velocity)
    (T : Event → Event) (x : Event) :
    (legScale A f T • route G T) x = A x • weakScore f G (before (T x)).1 :=
  normalize_leg f G (A x) (T x)

theorem four_eq (A : Event → ℝ) (f : Velocity → ℝ) (G : Velocity → Velocity) :
    four (legScale A f id) (legScale A f exchange)
      (legScale A f reversal) (legScale A f (exchange ∘ reversal))
      (route G id) (route G exchange) (route G reversal) (route G (exchange ∘ reversal)) =
      A • jump f G := by
  funext x
  have hx (y : Event) : (before (exchange y)).1 = (before y).2 := rfl
  simp only [four,Pi.sub_apply,Pi.add_apply,legScale_eq,Function.comp_apply,hx,
    before_reverse,id_eq]
  change _ = A x • (parallelScore f G (before x) - parallelScore f G (after x))
  simp only [parallelScore,smul_sub,smul_add]

variable {A : Event → ℝ} {As : ℕ → Event → ℝ} {K : ℝ≥0∞}

theorem jump_lower (hu : (𝒰 : Filter ℕ) ≤ atTop) (h : Weak volume 𝒰 Gs G)
    (hf : Varying volume seq f) (hp : ∀ᵐ v ∂volume, 0 < f v) (ha : Varying events As A)
    (hk : ∀ᶠ n in (𝒰 : Filter ℕ),
      squareIntegral events (As n • jump (seq n) (Gs n)) ≤ K) :
    squareIntegral events (A • jump f G) ≤ K := by
  have ht {T : Event → Event} (ht : MeasurePreserving T events events) :
      Varying events (fun n => legScale (As n) (seq n) T) (legScale A f T) :=
    ha.div (hf.divisor.compose ht.quasiMeasurePreserving)
      (ht.quasiMeasurePreserving.ae (divisor_ae hp))
  have hv {T : Event → Event} (ht : MeasurePreserving T events events) :
      Weak events 𝒰 (fun n => route (Gs n) T) (route G T) := h.leg.preserving ht
  have h₁ := MeasurePreserving.id events
  have h₂ := exchange_preserving
  have h₃ := reversal_preserving
  have h₄ := h₂.comp h₃
  rw [← four_eq]
  exact four_lower hu (ht h₁) (ht h₂) (ht h₃) (ht h₄) (hv h₁) (hv h₂) (hv h₃) (hv h₄)
    (by simpa only [four_eq] using hk)

end Continuation.Viscosity
end FengWangKac.Boltzmann
