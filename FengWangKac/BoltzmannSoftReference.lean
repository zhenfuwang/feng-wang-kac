import FengWangKac.BoltzmannSoftSolution

/-! # Measurability and local time regularity of the reflected collision operator -/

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
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}

theorem measurable_softQ (b : Angular) (γ : ℝ) (hu : Measurable (Function.uncurry u)) :
    Measurable (Function.uncurry fun t => softQ b γ (u t)) := by
  let g := fun (z : ((ℝ × Velocity) × Velocity) × Direction) =>
    (((z.1.1.2,z.1.2) : Pair),z.2)
  have hg : Measurable g := by unfold g; fun_prop
  have ht : Measurable (fun z : ((ℝ × Velocity) × Velocity) × Direction => z.1.1.1) := by
    fun_prop
  have hh : ∀ k : ((ℝ × Velocity) × Velocity) × Direction → Event, Measurable k →
      Measurable (fun z => gainRatio (u z.1.1.1) (k z) - 1) := by
    intro k hk
    have ho := continuous_outgoing.measurable.comp hk
    exact (((hu.comp (ht.prodMk ho.fst)).mul (hu.comp (ht.prodMk ho.snd))).div
      ((hu.comp (ht.prodMk hk.fst.fst)).mul (hu.comp (ht.prodMk hk.fst.snd)))).sub measurable_const
  have hm := ((full b γ).measurable.comp hg).mul ((hh g hg).add
    (hh _ (hg.fst.prodMk (measurable_mirror_axis.comp hg))))
  have hi := (measurable_const (a := (1:ℝ)/2)).mul
    (hm.stronglyMeasurable.integral_prod_right' (ν := surface)).measurable
  have hj := hi.mul (hu.comp (measurable_fst.fst.prodMk measurable_snd))
  exact (hj.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.mul hu

def softDerivativeBound (a m L B R : ℝ) :=
  softBound a m L B * (1 + R^2) * (thermalScale a * L)

theorem RegularSlice.collision_bound (h : RegularSlice f a m L) (hb : b.Folded)
    (hl : -3 ≤ γ) (hγ : γ ≤ 0) (hv : ‖v‖ ≤ R) :
    |softQ b γ f v| ≤ softDerivativeBound a m L b.betaTwo R := by
  rw [softQ,abs_mul,abs_of_pos (h.density.pos v)]
  refine mul_le_mul ((h.projection_bound hb (fun _ => le_rfl) hl hγ v).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hv 2))
      (softBound_nonneg h.temperature h.bound_pos.le b.second_pos.le)))
    (h.bounds.upper_const v) (h.density.pos v).le ?_
  exact mul_nonneg (softBound_nonneg h.temperature h.bound_pos.le b.second_pos.le)
    (by positivity)

theorem SoftSolution.reference (h : SoftSolution b γ u T a m L) (hb : b.Folded)
    (hl : -3 ≤ γ) (hγ : γ ≤ 0) (R : ℝ) :
    TimeReference (freeze u T) (fun t => softQ b γ (freeze u T t)) 0 T R
      (gaussianFloor (thermalScale a*m) (1/(2*a)) R)
      (max (thermalScale a*L) (softDerivativeBound a m L b.betaTwo R)) := by
  have hc := h.curve
  have h₀ := h.initial.bounds
  refine ⟨h.time,h₀.floor_pos R,?_,hc.density,hc.measurable,measurable_softQ _ _ hc.measurable,
    fun t ht v hv => ⟨(hc.bounds t ht).local_floor hv,
      ((hc.bounds t ht).upper_const v).trans (le_max_left _ _)⟩,?_,
    ae_of_all _ fun v _ t ht => h.frozen_equation v ht⟩
  · refine le_trans ?_ (le_max_left _ _)
    have he : thermalScale a*m ≤ thermalScale a*L := by
      simpa [bell] using (h₀.lower 0).trans (h₀.upper 0)
    exact le_trans (mul_le_of_le_one_right h₀.lower_pos.le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr h₀.exponent.le) (sq_nonneg _)))) he
  intro t ht v hv
  rw [freeze_eq u ht]
  exact ((h.slice t ht).collision_bound hb hl hγ hv).trans (le_max_right _ _)

end FengWangKac.Boltzmann
