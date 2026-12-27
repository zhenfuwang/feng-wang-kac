import FengWangKac.BoltzmannWeakLimit

/-!
# The particle law for soft potentials and Maxwell molecules

The limit is taken at fixed particle number and at each nonnegative time.
It is constructed by removing both cutoffs in the same reversible equation.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}

/-- A finite-frequency law with the prescribed product initial condition. -/
structure CutoffSolution (W : Rate) (f : Velocity → ℝ) (C a : ℝ)
    (X : ℝ → Configuration n → ℝ) : Prop where
  initial : X 0 =ᵐ[volume] tensorDensity f
  law : ∀ t, 0 ≤ t → ParticleLaw f C a (X t)
  derivative : ∀ G : Configuration n → ℝ, MemLp G 2 → ∀ t, 0 ≤ t →
    HasDerivAt (fun s => ∫ V, G V * X s V) (∫ V, X t V * master W G V) t

/-- The non-cutoff master equation with compact twice differentiable tests. -/
structure WeakMaster (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (C a : ℝ)
    (X : ℝ → Configuration n → ℝ) : Prop where
  initial : X 0 =ᵐ[volume] tensorDensity f
  law : ∀ t, 0 ≤ t → ParticleLaw f C a (X t)
  spatial : ∀ G : Configuration n → ℝ, ContDiff ℝ 2 G → HasCompactSupport G →
    ∀ t, 0 ≤ t → Integrable (fun V => X t V * generator b γ G V)
  weak : ∀ G : Configuration n → ℝ, ContDiff ℝ 2 G → HasCompactSupport G →
    ∀ t, 0 ≤ t → IntervalIntegrable (fun s => action b γ G (X s)) volume 0 t ∧
      (∫ V, G V * X t V) = (∫ V, G V * tensorDensity f V) +
        ∫ s in (0:ℝ)..t, action b γ G (X s)

namespace GaussianDatum

theorem cutoff_solution (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hb : b.Folded)
    (hγ : γ ≤ 0) (hε : ε ∈ Ioc (0:ℝ) (π/2)) :
    CutoffSolution (cutoff b γ ε) f C a (fun t => hf.truncated hn hb hγ ε t) := by
  refine ⟨?_,fun _ ht => hf.truncated_law hn hb hγ ε ht,?_⟩
  · simp only [truncated,Form.flow_zero]
    exact hf.initial_ae n
  intro G hg t _
  simp only [truncated,regularized_eq hn hb hγ hε.1 hε.2]
  exact master_derivative hn (cutoff_frequency hb hγ hε.1 hε.2) _ hg t

theorem weak_master (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hb : b.Folded)
    (hl : -3 ≤ γ) (hγ : γ ≤ 0) :
    WeakMaster b γ f C a (fun t => hf.solution hn hb hγ t) := by
  refine ⟨hf.solution_zero hn hb hγ,fun _ ht => hf.law hn hb hγ ht,?_,
    fun _ hd hc _ ht => hf.weak hn hb hl hγ hd hc ht⟩
  intro G hd hc t ht
  obtain ⟨D,hg⟩ := test_bound hd hc
  exact (hf.law hn hb hγ ht).integrable_test hn hb hl hγ hf.decay hg

theorem solution_independent {C' a' : ℝ} (hf : GaussianDatum f C a)
    (hf' : GaussianDatum f C' a') (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0) (t : ℝ) :
    hf.solution hn hb hγ t = hf'.solution hn hb hγ t := by
  have he : hf.initial n = hf'.initial n :=
    Lp.ext ((hf.initial_ae n).trans (hf'.initial_ae n).symm)
  rw [solution,solution,he]

end GaussianDatum

/-- Section 2, particle limit proposition. For each N the same family of
cutoff solutions converges in L¹ at every nonnegative time. -/
theorem particle_limit (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hb : b.Folded)
    (hl : -3 < γ) (hγ : γ ≤ 0) :
    ∃ (X : ℝ → Configuration n → ℝ) (Y : ℝ → ℝ → Configuration n → ℝ),
      WeakMaster b γ f C a X ∧
      (∀ ε ∈ Ioc (0:ℝ) (π/2), CutoffSolution (cutoff b γ ε) f C a (Y ε)) ∧
      ∀ t, 0 ≤ t → Tendsto (fun ε => ∫ V, |Y ε t V - X t V|) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  ⟨fun t => hf.solution hn hb hγ t,fun ε t => hf.truncated hn hb hγ ε t,
    hf.weak_master hn hb hl.le hγ,fun _ hε => hf.cutoff_solution hn hb hγ hε,
    fun _ ht => hf.solution_limit hn hb hγ ht⟩

end FengWangKac.Boltzmann
