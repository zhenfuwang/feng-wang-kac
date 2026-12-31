import FengWangKac.BoltzmannHSLwbResponse

/-! # The pair resolvent on each collision shell and its compact support -/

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

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem extract_point (hij : i ≠ j) (V : Configuration n) (u v : Velocity) :
    extract i j (point i j V u v) = assemble u v := extract_replace hij _ _

theorem speed_point (hij : i ≠ j) (V : Configuration n) (u : Velocity)
    (hr : 0 < r) (e : Direction) :
    speed (extract i j (point i j V u (r • (e:Velocity)))) = r := by
  rw [extract_point hij,speed,relative_assemble,norm_smul,unit_norm,mul_one,
    Real.norm_of_nonneg hr.le]

theorem direction_point (hij : i ≠ j) (V : Configuration n) (u : Velocity)
    (hr : 0 < r) (e : Direction) :
    incoming (extract i j (point i j V u (r • (e:Velocity)))) = e := by
  apply Subtype.ext
  rw [incoming_eq (by rw [speed_point hij _ _ hr]; exact hr.ne'),
    speed_point hij _ _ hr,extract_point hij,relative_assemble,inv_smul_smul₀ hr.ne']

theorem collide_point (hij : i ≠ j) (V : Configuration n) (u : Velocity)
    (hr : 0 < r) (e d : Direction) :
    collide i j (point i j V u (r • (e:Velocity))) d =
    point i j V u (r • (d:Velocity)) := by
  rw [collide,if_neg hij,outgoing,speed_point hij _ _ hr,extract_point hij,center_assemble]
  funext k
  simp only [point,replacePair]
  split_ifs <;> rfl

theorem along_point (hij : i ≠ j) (hf : Continuous F) (V : Configuration n)
    (u : Velocity) (hr : 0 < r) (e : Direction) :
    along i j hf (point i j V u (r • (e:Velocity))) = sectionOf i j hf V u r := by
  ext d
  rw [along_apply hij,collide_point hij _ _ hr,section_apply]

theorem response_point (P : ℝ → SphereOperator) (h γ : ℝ) (hij : i ≠ j)
    (hf : Continuous F) (V : Configuration n) (u : Velocity) (hr : 0 < r) (e : Direction) :
    response P h γ i j hf (point i j V u (r • (e:Velocity))) =
    P (h*r^γ) (sectionOf i j hf V u r) e := by
  rw [response,speed_point hij _ _ hr,if_neg hr.ne',direction_point hij _ _ hr,
    along_point hij _ _ _ hr]

theorem section_response (P : ℝ → SphereOperator) (h γ : ℝ) (hij : i ≠ j)
    (hf : Continuous F) (hg : Continuous (response P h γ i j hf))
    (V : Configuration n) (u : Velocity) (hr : 0 < r) :
    sectionOf i j hg V u r = P (h*r^γ) (sectionOf i j hf V u r) :=
  ContinuousMap.ext fun e => response_point P h γ hij hf V u hr e

theorem response_collide (P : ℝ → SphereOperator) (h γ : ℝ) (hij : i ≠ j)
    (hf : Continuous F) (hx : 0 < speed (extract i j V)) (e : Direction) :
    response P h γ i j hf (collide i j V e) =
    P (h * speed (extract i j V) ^ γ) (along i j hf V) e := by
  rw [collide,if_neg hij]
  exact response_point P h γ hij hf V _ hx e

theorem response_support (P : ℝ → SphereOperator) (h γ : ℝ) (hij : i ≠ j)
    (hf : Continuous F) (hc : HasCompactSupport F) :
    HasCompactSupport (response P h γ i j hf) := by
  obtain ⟨R,hR⟩ := ((show IsCompact (tsupport F) from hc).image
    contDiff_momentumEnergy.continuous.snd).bddAbove
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Configuration n) (√(n + R))) ?_
  intro V hV
  have hi : (momentumEnergy V).2 ≤ R := by
    by_contra hn
    refine hV (response_zero _ _ _ hij hf fun d => ?_)
    by_contra ht
    have hh := hR (Set.mem_image_of_mem _ (subset_tsupport F ht))
    exact hn (by simpa only [conserved] using hh)
  rw [Metric.mem_closedBall,dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  refine (norm_sq_le_energy V).trans ?_
  rw [energy_eq_momentumEnergy]
  exact add_le_add le_rfl hi

end ParticleFI
end FengWangKac.Boltzmann
