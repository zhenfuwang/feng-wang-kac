import FengWangKac.BoltzmannStaticSite

/-! # Finite nets for one-site laws with bounded Fisher information and energy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}
open ParticleFI ParticleFI.Marginal
variable {a₀ j₀ k₀ n₀ : ℕ} {i₀ i₁ : Fin m}
variable {e : Fin j₀ ⊕ Fin m ≃ Fin n}
open Continuation.Viscosity Continuation.Viscosity.Comparison
namespace Static
variable {x₀ y₀ w₀ z₀ H₁ P₀ D₁ Q₁ S₀ m₀ : ℝ} {k₁ : ℕ} {ξ η : Velocity → ℝ}

def sites (M : ℝ) : Set Viscosity.Space :=
  {u | ∃ g I, Site g I 0 ∧ siteCost g I 0 ≤ M ∧ u = Viscosity.embed g}

theorem site_energy (hf : Site f I 0) (hh : siteCost f I 0 ≤ M) :
    Expected volume (fun V : Configuration 1 => FengWangKac.energy V * tensorDensity f V) M := by
  let D := fun v => bracket v^(2+(0:ℝ))*f v
  have he : Expected volume D M := hf.moment_le.trans hh
  have h₁ : (fun V : Configuration 1 => FengWangKac.energy V * tensorDensity f V) =
      D ∘ single.symm := by
    funext V
    obtain ⟨v,rfl⟩ := single.surjective V
    simp only [Function.comp_apply,MeasurableEquiv.symm_apply_apply,single_product,
      FengWangKac.energy,Fin.sum_univ_one,D,add_zero,Real.rpow_two]
    rfl
  rw [h₁]
  have ht := single_preserving.symm single
  exact ⟨ht.integrable_comp_of_integrable he.integrable,(ht.integral_comp' D).trans_le he.le⟩

theorem site_subsequence {X : ℕ → Viscosity.Space} (h : ∀ n, X n ∈ sites M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (X ∘ φ) := by
  choose g I hg hb he using h
  obtain ⟨φ,hφ,hc⟩ := variation_compact (fun n => (hg n).one (hb n))
    (fun n => site_energy (hg n) (hb n))
  refine ⟨φ,hφ,Metric.cauchySeq_iff.mpr fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
  refine ⟨N,fun n hn k hk => ?_⟩
  have hi (n) := (hg (φ n)).density.integrable
  have ht := hN n hn k hk
  rw [Marginal.dist_embed (tensorDensity_integrable (hi n))
    (tensorDensity_integrable (hi k)),one_variation] at ht
  rwa [Function.comp_apply,Function.comp_apply,he,he,Viscosity.dist_embed (hi n) (hi k)]

theorem sites_bounded (M : ℝ) : TotallyBounded (sites M) := by
  suffices IsCompact (closure (sites M)) from this.totallyBounded.subset subset_closure
  apply UniformSpace.isCompact_iff_isSeqCompact.mpr
  intro X hX
  choose Y hY hdist using fun n => Metric.mem_closure_iff.mp (hX n)
    (1/((n:ℝ)+1)) (by positivity)
  obtain ⟨φ,hφ,hc⟩ := site_subsequence hY
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z,isClosed_closure.mem_of_tendsto hz
    (.of_forall fun _ => subset_closure (hY _)),φ,hφ,?_⟩
  have ht : Tendsto (fun n => dist (X n) (Y n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun _ => (hdist _).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => dist_triangle (X (φ n)) (Y (φ n)) z) ?_)
  simpa only [zero_add] using
    (ht.comp hφ.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.mp hz)

end Static
end Late
end FengWangKac.Boltzmann
