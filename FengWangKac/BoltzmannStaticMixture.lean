import FengWangKac.BoltzmannStaticVariance

/-! # Empirical upper bounds for exchangeable mixtures -/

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
variable {T₁ : Finset (Velocity → ℝ)} {r₁ : ℝ}
open Sharp.Rosenthal
variable {Y₁ : ∀ k, Configuration k → ℝ} {Λ₁ : DeFinetti Y₁ I}

def noise (T : Finset (Velocity → ℝ)) (ε : ℝ) (n : ℕ) :=
  (T.card:ℝ) * (ε + (1/ε)/n)

theorem Menu.sample (hT : Menu T₁) (hf : Density f) (hg : Density g)
    (hn : 0 < (n:ℝ)) (hε : 0 < ε) :
    Marginal.expect (tensorDensity (N := n) f) (hT.response g) ≤
      positiveMass g f + noise T₁ ε n := by
  haveI := particle_law_probability (tensorDensity_integrable (N := n) hf.integrable)
    (ae_of_all _ (tensorDensity_nonneg hf.nonneg)) (tensorDensity_mass_one hf.mass)
  have he : positiveMass f g = positiveMass g f := by
    have hi := velocityL1_comm f g
    rw [distance_positiveMass hf hg,distance_positiveMass hg hf] at hi
    linarith
  have hs := Expected.sum (u := fun ξ V => |Boltzmann.sampleMean ξ V - read f ξ|)
    (b := fun _ => ε + (1/ε)/n) T₁ (fun ξ hξ => deviation hf (hT.unit ξ hξ) hn hε)
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  have hu := (Expected.const _ (positiveMass g f)).add hs
  rw [Marginal.expect,← ParticleFisher.integral_law (tensorDensity_integrable hf.integrable)
    (ae_of_all _ (tensorDensity_nonneg hf.nonneg))]
  refine (hu.mono (hT.meas _ _) (hT.nonneg _) ?_).le
  intro V
  rw [response,Finset.sup'_apply]
  refine Finset.sup'_le _ _ fun ξ hξ => ?_
  have hd := Finset.single_le_sum (s := T₁)
    (f := fun ζ => |Boltzmann.sampleMean ζ V - read f ζ|) (fun _ _ => abs_nonneg _) hξ
  have hh := read_le hf hg (hT.unit ξ hξ)
  rw [he] at hh
  linarith only [hh,hd,le_abs_self (Boltzmann.sampleMean ξ V - read f ξ)]

theorem Menu.mixture (hT : Menu T₁) (hg : Density g) (Λ₁ : DeFinetti Y₁ I)
    (hi : Integrable (Y₁ n)) (hn : 0 < (n:ℝ)) (hε : 0 < ε) :
    Marginal.expect (Y₁ n) (hT.response g) ≤
      Comparison.total Λ₁ g + noise T₁ ε n := by
  obtain ⟨ha,hb⟩ := Comparison.exchange Λ₁ (hT.meas g n) (hT.integrable hg hi)
  rw [hb]
  refine (integral_mono ha ((total_int Λ₁ hg).add (integrable_const (noise T₁ ε n)))
    (fun ξ => hT.sample (Λ₁.density ξ) hg hn hε)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (total_int Λ₁ hg) (integrable_const _)]
  simp [Comparison.total]

theorem sample_size (r : ℕ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n : ℕ, 0 < n ∧ r * (ε + (1/ε)/n) ≤ δ := by
  obtain ⟨ε,hε,he⟩ := small_factor (half_pos hδ) r
  have ht : Tendsto (fun n : ℕ => r * (ε + (1/ε)/n)) atTop (𝓝 (r*ε)) := by
    simpa only [noise,add_zero] using
      (tendsto_const_nhds (x := ε) |>.add
        (tendsto_const_nhds (x := 1/ε) |>.div_atTop tendsto_natCast_atTop_atTop)).const_mul
          (r:ℝ)
  have h₁ : (r:ℝ)*ε < δ := by linarith
  exact ⟨ε,hε,((eventually_gt_atTop 0).and (ht.eventually (ge_mem_nhds h₁))).exists⟩

theorem small_noise (T : Finset (Velocity → ℝ)) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n : ℕ, 0 < n ∧ noise T ε n ≤ δ :=
  sample_size T.card hδ

end Static
end Late
end FengWangKac.Boltzmann
