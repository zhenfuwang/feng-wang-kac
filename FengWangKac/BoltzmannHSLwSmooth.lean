import FengWangKac.BoltzmannHSLwResolvent

/-! # Differentiating angular resolvents in the collision frequency -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator}

theorem Resolvent.product (hP : Resolvent P) (hs : 0 < s) (ht : 0 < t) :
    P s * (1 + ((s-t)/t) • (1 - P t)) = P t := by
  ext f
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.sub_apply,hP.identity hs ht f]

theorem Resolvent.smooth (hP : Resolvent P) (ht : 0 < t) :
    ContDiffAt ℝ ∞ P t := by
  let Q : ℝ → SphereOperator := fun s => 1 + ((s-t)/t) • (1 - P t)
  have hq : ContDiff ℝ ∞ Q := by
    unfold Q
    exact contDiff_const.add (((contDiff_id.sub contDiff_const).div_const t).smul contDiff_const)
  have he : Q t = 1 := by
    unfold Q
    rw [sub_self,zero_div]
    ext f e
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,zero_smul,add_zero]
  have hu : IsUnit (Q t) := he.symm ▸ isUnit_one
  have hi : ContDiffAt ℝ ∞ Ring.inverse (Q t) := contDiffAt_ringInverse (R := SphereOperator) (n := ∞) ℝ hu.unit
  have hh : ContDiffAt ℝ ∞ (fun s => P t * Ring.inverse (Q s)) t :=
    (contDiffAt_const (c := P t)).clm_comp (hi.comp t hq.contDiffAt)
  refine hh.congr_of_eventuallyEq ?_
  have ho : IsOpen {T : SphereOperator | IsUnit T} := Units.isOpen (R := SphereOperator)
  have hu' : ∀ᶠ s in 𝓝 t, IsUnit (Q s) := hq.continuous.continuousAt (ho.mem_nhds hu)
  filter_upwards [lt_mem_nhds ht,hu'] with s hs hs'
  have eq : P s * Q s = P t := hP.product hs ht
  rw [← eq,mul_assoc,Ring.mul_inverse_cancel _ hs',mul_one]

/-- A differentiated equation expressed via the same resolvent. The angular
generator need not act continuously on the ambient function space. -/
theorem Resolvent.derivative (hP : Resolvent P) {k : ℝ → ℝ} {k' : ℝ}
    {F G : ℝ → SphereFunction} {F' G' : SphereFunction}
    (hk : HasDerivAt k k' t) (ht : 0 < k t)
    (hf : HasDerivAt F F' t) (hg : HasDerivAt G G' t)
    (he : ∀ᶠ s in 𝓝 t, P (k s) (F s) = G s) :
    G' = P (k t) (F' - (k'/k t) • (F t - G t)) := by
  have h₁ : HasDerivAt (fun s => (k t - k s)/k s) (-(k'/k t)) t := by
    convert ((hasDerivAt_const t (k t)).sub hk).div hk ht.ne' using 1
    simp only [Pi.sub_apply,sub_self]
    field_simp
    ring
  have h₂ : HasDerivAt (fun s => F s + ((k t - k s)/k s) • (F s - G s))
      (F' - (k'/k t) • (F t - G t)) t := by
    simpa only [sub_self,zero_div,zero_smul,zero_add,add_zero,neg_smul,sub_eq_add_neg]
      using hf.add (h₁.smul (hf.sub hg))
  refine hg.unique (((P (k t)).hasFDerivAt.comp_hasDerivAt t h₂).congr_of_eventuallyEq ?_)
  filter_upwards [he,hk.continuousAt.eventually (lt_mem_nhds ht)] with s hs hs'
  change G s = P (k t) (F s + ((k t - k s)/k s) • (F s - G s))
  rw [← hs,hP.identity ht hs']

end ParticleFI
end FengWangKac.Boltzmann
