import FengWangKac.BoltzmannSquareTubeFailure
import FengWangKac.BoltzmannSquareTubeClassical
import FengWangKac.BoltzmannCriticalCorollary
import FengWangKac.BoltzmannCurvatureUniversal

/-! # Uniform entropic chaos need not admit a square-integrable comparison -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.PacketsTest
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
open Packets Matching
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}

theorem regular_failure (hq : LogSolution b γ q T c C a A L) (hT : 0 < T)
    (he : Data (velocityLaw (q 0))) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hν : ν₀ < 1) (Z : ℝ → ℝ) : ¬ Envelope (full b γ) q T Z := by
  have hi := fun t ht => classical_flux hq hb hγ hg hd hν (t := t) ht
  obtain ⟨d,hd',hh⟩ := window_lower_of_flux (u := q) hγ
    (fun _ ht => (hq.slice _ ht).density)
    (fun _ ht => (hq.slice _ ht).continuous.measurable)
    (fun _ ht => (hi _ ht).1) (fun _ ht => (hi _ ht).2)
    hb hν hq (fun _ _ => EventuallyEq.rfl) (log_start hq hb.folded hγ hT) he
  exact fun h => impossible hT h hd' hh

theorem separation {g : SchwartzMap Velocity ℝ} (hf : Example g c C L)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : -2 ≤ γ + ν₀) (hν : ν₀ < 1) :
    let Z := particles hf.initial_datum.slice hb.folded hγ
    ∃ u, GlobalClassical b γ u ∧ Conclusions b γ g C (1/512) L u Z ∧
      UniformChaos Z u ∧ ∀ T > (0:ℝ), ∀ K, ¬ Envelope (full b γ) u T K := by
  intro Z
  obtain ⟨u,hg',hu⟩ := classical_through_critical hf.initial_datum hb hγ hg hd hc
  refine ⟨u,hg',hu,hu.chaos,fun T hT => ?_⟩
  obtain ⟨c',K,r,B,hq⟩ := hu.solution T hT.le
  exact regular_failure hq hT (by rw [hu.initial]; exact hf.data) hb hγ hg hd hν

/-- The same datum works for every folded angular power order below one
at kinetic exponent -2. No separate sphere inequality is assumed. -/
theorem endpoint :
    ∃ g : SchwartzMap Velocity ℝ, ∃ c C L : ℝ, ∃ hf : Example g c C L,
    ∀ {b : Angular} {β : ℝ → ℝ} {ν l D : ℝ} (hb : PowerAngles b β ν (π/2) l D),
    ν < 1 →
    let Z := particles hf.initial_datum.slice hb.folded (show VerySoft (-2) by norm_num [VerySoft])
    ∃ u : ℝ → Velocity → ℝ, u 0 = (g : Velocity → ℝ) ∧ GlobalClassical b (-2) u ∧ UniformChaos Z u ∧
      ∀ T > (0:ℝ), ∀ K, ¬ Envelope (full b (-2)) u T K := by
  obtain ⟨g,c,C,L,hf⟩ := example_exists
  refine ⟨g,c,C,L,hf,?_⟩
  intro b β ν l D hb hν Z
  obtain ⟨u,hg,hu,hz,he⟩ := separation hf hb (show VerySoft (-2) by norm_num [VerySoft])
    (Curvature.sphere_gap (unfolded b)) (by norm_num) (by linarith [hb.exponent.1]) hν
  exact ⟨u,hu.initial,hg,hz,he⟩

end Continuation.Fluctuation.PacketsTest
end FengWangKac.Boltzmann
