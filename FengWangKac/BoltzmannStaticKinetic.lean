import FengWangKac.BoltzmannStaticEstimate

/-! # Energy and reference bounds uniform along the kinetic evolution -/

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
variable {P₂ : (Configuration n → ℝ) → ℝ} {M₀ E₁ J₀ a₁ b₁ : ℝ}
variable {P₃ : (Configuration (n-j₀) → ℝ) → ℝ}
variable {r₀ N₀ : ℕ} {F₁ : Configuration k₁ → ℝ} {U₁ : ∀ k, ℝ → Configuration k → ℝ}
open Continuation.Partial.Smoothing Appendix Appendix.ClassicalUpgrade
open EntropySupport KacFisherPropagation
variable {S₁ : Scheme b γ f} {ρ₀ : ℕ → ℕ}
variable {A₁ : Mixture b γ f I U₁}

theorem energy_value (hl : S₁.Limit φ u) (ht : 0 ≤ t) :
    Integrable (fun v => weight 0 v * u t v) ∧ energyMean (u t) = 1 + Marginal.moment f := by
  have hi := (hl.density _ ht).integrable
  have hj := (hl.quadratic ht energy_test).1
  have he : (fun v => weight 0 v * u t v) = fun v => u t v + ‖v‖^2 * u t v := by
    funext v
    rw [weight,add_zero,Real.rpow_two,bracket_sq,add_mul,one_mul]
  rw [energyMean,he,integral_add hi hj,(hl.density _ ht).mass,(hl.conserved ht).energy]
  exact ⟨hi.add hj,rfl⟩

theorem balanced (hl : S₁.Limit φ u) (hf : Appendix.Datum f C a L)
    (hz : ParticleLaw f M d F) (ht : 0 ≤ t) :
    Balance F (u t) (1 + Marginal.moment f) := by
  have hh (i : Fin n) :
      Integrable (weigh 0 i F) ∧ marginalMean F i (weight 0) = 1 + Marginal.moment f := by
    obtain ⟨hi,he⟩ := single_energy hf.density (datum_energy hf) hz i
    have hx : (fun V => F V * weight 0 (V i)) = fun V => F V + ‖V i‖^2 * F V := by
      funext V
      rw [weight,add_zero,Real.rpow_two,bracket_sq,mul_add,mul_one,mul_comm (F V)]
    change Integrable (fun V => F V * weight 0 (V i)) ∧ _
    rw [marginalMean,hx,integral_add hz.integrable hi,hz.mass,he]
    exact ⟨hz.integrable.add hi,rfl⟩
  refine ⟨fun i => ⟨(hh i).1,(hh i).2.le⟩,fun i => ?_⟩
  exact (hh i).2.trans (energy_value hl ht).2.symm

theorem references (hl : S₁.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (m : ℕ) :
    ∃ C M, ∀ t ≥ 0, Reference (version S₁ φ t) m C M := by
  obtain ⟨d,A,hf⟩ := CompactChaos.uniform_floor S₁ φ hb
  have hv := version_limit hl
  obtain ⟨M,hM,hh⟩ := hv.moment (2*(m+1)) (by positivity)
  refine ⟨|log d|+A,M,fun t ht => ?_⟩
  have h₀ := (hf t ht).amplitude
  have ha := (hf t ht).exponent
  refine ⟨version_density hl ht,by positivity,fun v => ?_,(energy_value hv ht).1,hM.le,?_⟩
  · have hx := Real.log_le_log (show 0 < bell d A v from mul_pos h₀ (exp_pos _))
      ((hf t ht).lower v)
    rw [bell,Real.log_mul h₀.ne' (exp_pos _).ne',Real.log_exp] at hx
    rw [weight,add_zero,Real.rpow_two,bracket_sq]
    linarith only [hx,neg_le_abs (log d),ha,mul_nonneg (abs_nonneg (log d)) (sq_nonneg ‖v‖)]
  have he : (fun v => weight 0 v ^ (m+1) * version S₁ φ t v) =
      Relaxation.weight (2*(m+1)) (version S₁ φ t) := by
    funext v
    rw [weight,add_zero,Real.rpow_two,Relaxation.weight,pow_mul]
  rw [he]
  exact hh t ht

end Static
end Late
end FengWangKac.Boltzmann
