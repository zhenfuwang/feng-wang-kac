import FengWangKac.BoltzmannParticleLimit
import FengWangKac.BoltzmannStrongEntropy
import FengWangKac.BoltzmannGoodCut

/-! # Removing particle cutoffs with a moving tensor reference density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

theorem GaussianDatum.entropy_limit (hf : GaussianDatum f C a)
    (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0) (ht : 0 ≤ t)
    {q : Velocity → ℝ} {Q : ℝ → Velocity → ℝ} {R : ℝ → ℝ}
    (hq : PositiveDensity q) (hl : ∀ v, Tendsto (fun ε => Q ε v) (𝓝[>] (0:ℝ)) (𝓝 (q v)))
    (he : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      EntropyPair (hf.truncated hn hb hγ ε t) (tensorDensity (Q ε)) ∧
      normalizedEntropy (hf.truncated hn hb hγ ε t) (tensorDensity (Q ε)) ≤ R ε)
    (hr : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 K)) :
    EntropyPair (hf.solution hn hb hγ t) (tensorDensity q) ∧
    normalizedEntropy (hf.solution hn hb hγ t) (tensorDensity q) ≤ K := by
  refine entropy_strong_limit (Q := fun ε => tensorDensity (Q ε)) hn
    (strong_limit hn hb hγ ht (hf.initial n)) (ae_of_all _ fun V => ?_)
    (hf.law hn hb hγ ht).mass (tensorDensity_mass_one hq.mass)
    (ae_of_all _ (tensorDensity_pos hq.pos)) he hr
  exact tendsto_finset_prod _ fun i _ => hl (V i)

/-- Uniform entropy per particle, with finiteness at each time included explicitly. -/
structure UniformEntropy (X : ℝ → Configuration n → ℝ) (u : ℝ → Velocity → ℝ) (K : ℝ) : Prop where
  finite : ∀ t, 0 ≤ t → EntropyPair (X t) (tensorDensity (u t))
  pointwise : ∀ t, 0 ≤ t → normalizedEntropy (X t) (tensorDensity (u t)) ≤ K / (n:ℝ)
  uniform : sSup ((fun t => normalizedEntropy (X t) (tensorDensity (u t))) '' Ici 0) ≤ K / (n:ℝ)

theorem GaussianDatum.uniform_maxwell_limit (hf : GaussianDatum f C a) (hn : 2 ≤ n)
    (hb : b.Folded) {U : ℝ → ℝ → Velocity → ℝ}
    (hu : ∀ t, 0 ≤ t → PositiveDensity (u t))
    (hl : ∀ t, 0 ≤ t → ∀ v, Tendsto (fun ε => U ε t v) (𝓝[>] (0:ℝ)) (𝓝 (u t v)))
    (he : ∀ ε, GoodCut b ε → ∀ {X : ℝ → Configuration n → ℝ},
      CutoffSolution (full (angleCut b ε) 0) f C a X → ∀ t, 0 ≤ t →
      EntropyPair (X t) (tensorDensity (U ε t)) ∧
      normalizedEntropy (X t) (tensorDensity (U ε t)) ≤ K/(n:ℝ)) :
    UniformEntropy (fun t => hf.solution hn hb (le_refl 0) t) u K := by
  have hw (t : ℝ) (ht : 0 ≤ t) :
      EntropyPair (hf.solution hn hb (le_refl 0) t) (tensorDensity (u t)) ∧
      normalizedEntropy (hf.solution hn hb (le_refl 0) t) (tensorDensity (u t)) ≤ K/(n:ℝ) := by
    refine hf.entropy_limit hn hb (le_refl 0) ht (Q := fun ε => U ε t) (hu t ht)
      (hl t ht) ?_ tendsto_const_nhds
    filter_upwards [eventually_good_cut hb] with ε hε
    have hs := hf.cutoff_solution hn hb (le_refl 0) hε.range
    rw [← hε.full_eq_cutoff] at hs
    exact he ε hε hs t ht
  refine ⟨fun t ht => (hw t ht).1,fun t ht => (hw t ht).2,csSup_le ⟨_,0,left_mem_Ici,rfl⟩ ?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact (hw t ht).2

end FengWangKac.Boltzmann
