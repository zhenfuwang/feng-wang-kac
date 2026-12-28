import FengWangKac.BoltzmannISVExistence

/-! # Global estimates and uniform entropic chaos for the same family of particles -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ISV
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}

structure Conclusions (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (C a : ℝ)
    (u : ℝ → Velocity → ℝ) (Z : ∀ n, ℝ → State n) : Prop where
  initial : u 0 = f
  classical : GlobalClassical b γ u
  unique : ∀ q, q 0 = f → (∀ T > 0, Interior b γ q T) → EqOn q u (Ici 0)
  estimates : GlobalRates b γ u C a Z
  fisher : AntitoneOn (fun t => Fisher.information (u t)) (Ici 0)
  short : ∀ c A, TwoGaussians f c C a A → A < 2*a → ∀ T > 0, ∃ τ ∈ Ioc 0 T, ∃ R > 0,
    ∀ n, 2 ≤ n → FiniteRate (Z n) u τ (R/n)

theorem reference (hu : GlobalClassical b γ u) (hi : u 0 = f) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    Conclusions b γ f C a u (particles hf.slice hb.folded hγ) := by
  subst f
  exact ⟨rfl,hu,fun _ he hq => hu.unique hf hb hγ hq he,
    hu.rates hf hb hγ,Fisher.global hu hf hb hγ hg hd,
    fun _ _ h ha _ ht => initial_rate (hu.regular hf hb hγ) hf hb hγ h ha ht⟩

theorem corollary (hex : Existence) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Criterion (unfolded b) γ ν₀ Λ) :
    ∃ u, Conclusions b γ f C a u (particles hf.slice hb.folded hγ) := by
  obtain ⟨u,hi,hu⟩ := classical hex hf hb hγ hg
  exact ⟨u,reference hu hi hf hb hγ hg.gap hg.square⟩

theorem uniform (hex : Existence) (ha : AveragingTheorem) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Criterion (unfolded b) γ ν₀ Λ) :
    let Z := particles hf.slice hb.folded hγ
    ∃ u, Conclusions b γ f C a u Z ∧ Relaxes u (equilibriumDensity f) ∧
      UniformFloor u ∧ UniformChaos Z u := by
  obtain ⟨u,hi,hu⟩ := classical hex hf hb hγ hg
  subst f
  exact ⟨u,reference hu rfl hf hb hγ hg.gap hg.square,
    (Fisher.uniform hu hf hb hγ hg.gap hg.square ha).2⟩

end ISV

end FengWangKac.Boltzmann
