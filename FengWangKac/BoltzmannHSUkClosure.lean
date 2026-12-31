import FengWangKac.BoltzmannHSUkPerturbation

/-! # Compactness of initial laws with common Gaussian and score bounds -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Late
open Critical
variable {γ₀ γ₁ γ₂ : ℝ}

variable {I N : ℝ}
/-- Pointwise limits of the admissible initial laws. No second derivative
is assumed to exist at the limit. -/
def Cluster (f : Velocity → ℝ) (C a L : ℝ) : Prop :=
  ∃ seq : ℕ → Velocity → ℝ, (∀ n, Datum (seq n) C a L) ∧
    ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))

theorem cluster_compact (h : ∀ n, Datum (seq n) C a L) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f, Cluster f C a L ∧
      ∀ v, Tendsto (fun n => seq (φ n) v) atTop (𝓝 (f v)) := by
  have hu (n) (v) : |seq n v| ≤ C := by
    rw [abs_of_pos ((h n).density.pos _)]
    exact (h n).slice.bounds.upper_const _
  have hl (n) (v w) :
      |seq n v - seq n w| ≤ (|firstPrice C a L 0|+1)*dist v w + 0 := by
    rw [add_zero,dist_eq_norm]
    exact (slice_lipschitz (h n).slice _ _).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))
  obtain ⟨φ,hφ,f,hf⟩ := approximate_compactness (d := fun _ => 0)
    tendsto_const_nhds (by positivity : 0 < |firstPrice C a L 0|+1) hu hl
  exact ⟨φ,hφ,f,⟨_,fun n => h (φ n),hf⟩,hf⟩

theorem cluster_center (h : ∀ n, Datum (seq n) C a L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) : 0 < f 0 := by
  have hn (v) : 0 ≤ f v := ge_of_tendsto (ht v)
    (Eventually.of_forall fun n => ((h n).density.pos v).le)
  by_contra! he
  have hz := he.antisymm (hn 0)
  have hzero (v) : f v = 0 := by
    have hu (n : ℕ) : seq n v ≤ seq n 0 * exp (L * √(linearEnergy v) * ‖v‖) := by
      have hh := (h n).control.increment (linearEnergy_one v)
        (v := v) (show linearEnergy v ≤ linearEnergy v from le_rfl)
        (w := 0) (by show linearEnergy 0 ≤ linearEnergy v; simp [linearEnergy])
      rw [sub_zero] at hh
      rw [← Real.exp_log ((h n).density.pos v),← Real.exp_log ((h n).density.pos 0),
        ← exp_add,exp_le_exp]
      exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans hh))
    refine le_antisymm ?_ (hn v)
    simpa only [hz,zero_mul] using le_of_tendsto_of_tendsto (ht v)
      ((ht 0).mul_const _) (Eventually.of_forall hu)
  have hi : Integrable (bell C a) := (gaussian_integrable_velocity (h 0).decay).const_mul C
  have hm : Tendsto (fun n => ∫ v, seq n v) atTop (𝓝 (∫ v, f v)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (h n).slice.continuous.aestronglyMeasurable) hi (fun n => ae_of_all _ fun v => ?_)
      (ae_of_all _ ht)
    exact (Real.norm_of_nonneg ((h n).density.pos v).le).trans_le ((h n).upper v)
  have he' := tendsto_nhds_unique hm (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (h n).density.mass.symm))
  simp [hzero] at he'

theorem cluster_tail (h : ∀ n, Datum (seq n) C a L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) :
    ∃ j : ℕ, ∃ c > (0:ℝ), ∀ i : ℕ, LogSlice (seq (i+j)) c C a (L+1) L := by
  have h₀ := cluster_center h ht
  obtain ⟨j,hj⟩ := eventually_atTop.1 ((ht 0).eventually (lt_mem_nhds (half_lt_self h₀)))
  let c := f 0/2 * exp (-L)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨j,c,hc,fun i => ?_⟩
  have hg := (h (i+j)).slice
  refine ⟨hg.density,⟨hc,hg.bounds.upper_pos,hg.bounds.decay,hg.bounds.exponent,
    ?_,hg.bounds.upper⟩,hg.logControl⟩
  intro v
  have hi : f 0 / 2 < seq (i+j) 0 := hj (i+j) (by omega)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi.le (exp_pos _).le)
    (exp_pos _).le).trans (hg.bounds.lower v)

theorem cluster_l1 (h : ∀ n, Datum (seq n) C a L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) :
    Tendsto (fun n => velocityL1 (seq n) f) atTop (𝓝 0) := by
  obtain ⟨j,_,_,hs⟩ := cluster_tail h ht
  exact (tendsto_add_atTop_iff_nat j).mp
    (slice_l1_limit hs (fun v => (ht v).comp (tendsto_add_atTop_nat j)))

theorem Cluster.slices (h : Cluster f C a L) :
    ∃ seq : ℕ → Velocity → ℝ, (∀ n, Datum (seq n) C a L) ∧
      (∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) ∧
      ∃ c > (0:ℝ), ∀ n, LogSlice (seq n) c C a (L+1) L := by
  obtain ⟨seq,h,ht⟩ := h
  obtain ⟨j,c,hc,hs⟩ := cluster_tail h ht
  exact ⟨_,fun i => h (i+j),fun v => (ht v).comp (tendsto_add_atTop_nat j),c,hc,hs⟩

theorem Cluster.slice (h : Cluster f C a L) : ∃ c, LogSlice f c C a (L+1) L := by
  obtain ⟨seq,_,ht,c,_,hs⟩ := h.slices
  exact ⟨c,slice_limit hs ht⟩

theorem compact_initial (h : ∀ n, Datum (seq n) C a L) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f, Cluster f C a L ∧
      Tendsto (fun n => velocityL1 (seq (φ n)) f) atTop (𝓝 0) := by
  obtain ⟨φ,hφ,f,hf,ht⟩ := cluster_compact h
  exact ⟨φ,hφ,f,hf,cluster_l1 (fun n => h (φ n)) ht⟩

end Late
end Continuation
end FengWangKac.Boltzmann
