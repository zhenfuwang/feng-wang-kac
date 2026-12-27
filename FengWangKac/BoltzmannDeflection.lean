import FengWangKac.BoltzmannReflection
import FengWangKac.BoltzmannConfiguration
import FengWangKac.BoltzmannTaylor

/-! # Quadratic small-angle cancellation on the full configuration space -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}

variable {b : Angular} {γ ε C : ℝ} {G : Configuration n → ℝ}

def impulse (i j : Fin n) (z : Velocity) : Configuration n :=
  fun k => if k = i then z else if k = j then -z else 0

theorem impulse_add (i j : Fin n) (z u : Velocity) :
    impulse i j z + impulse i j u = impulse i j (z+u) := by
  funext k
  simp only [Pi.add_apply,impulse]
  split_ifs <;> simp [add_comm]

theorem impulse_norm (i j : Fin n) (z : Velocity) : ‖impulse i j z‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
  intro k
  unfold impulse
  split_ifs <;> simp

theorem collide_eq_add (h : i ≠ j) (V : Configuration n) (σ : Direction) :
    collide i j V σ = V + impulse i j (shift (extract i j V) σ) := by
  rw [collide,if_neg h,outgoing_shift]
  funext k
  by_cases hi : k = i
  · subst k
    simp [replacePair,impulse,extract]
  by_cases hj : k = j
  · subst k
    simp [replacePair,impulse,extract,h.symm,sub_eq_add_neg]
  simp [replacePair,impulse,hi,hj]

def jumpDiff (i j : Fin n) (G : Configuration n → ℝ) (V : Configuration n) (σ : Direction) :=
  G (collide i j V σ) - G V

def paired (i j : Fin n) (G : Configuration n → ℝ) (V : Configuration n) (σ : Direction) :=
  jumpDiff i j G V σ + jumpDiff i j G V (mirror (incoming (extract i j V)) σ)

theorem paired_bound (hg : TestBound G C) (h : i ≠ j) (V : Configuration n) (σ : Direction) :
    |paired i j G V σ| ≤ C * (speed (extract i j V) + speed (extract i j V)^2) *
      (1 - cosine (extract i j V) σ) := by
  let p := extract i j V
  let τ := mirror (incoming p) σ
  have hs (z : Velocity) := pow_le_pow_left₀ (norm_nonneg _) (impulse_norm i j z) 2
  have hh := hg.two_shifts V (impulse i j (shift p σ)) (impulse i j (shift p τ))
  unfold paired jumpDiff
  rw [collide_eq_add h,collide_eq_add h]
  refine hh.trans ?_
  rw [impulse_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (impulse_norm i j _)
    (hs (shift p σ))) (hs (shift p τ))) hg.nonneg).trans ?_
  change C * (‖shift p σ + shift p (mirror (incoming p) σ)‖ + ‖shift p σ‖^2 +
    ‖shift p (mirror (incoming p) σ)‖^2) ≤ C * (speed p + speed p^2) *
      (1 - dot (incoming p) σ)
  rw [shift_sum_norm,shift_square,shift_square,dot_mirror]
  exact le_of_eq (by ring)

theorem continuous_jumpDiff (hg : Continuous G) (i j : Fin n) (V : Configuration n) :
    Continuous (jumpDiff i j G V) :=
  (hg.comp ((continuous_collide i j).comp (continuous_const.prodMk continuous_id))).sub
    continuous_const

theorem continuous_paired (hg : Continuous G) (i j : Fin n) (V : Configuration n) :
    Continuous (paired i j G V) := by
  have hm : Continuous (mirror (incoming (extract i j V))) :=
    ((axial _).continuous.comp continuous_subtype_val).subtype_mk _
  exact (continuous_jumpDiff hg i j V).add ((continuous_jumpDiff hg i j V).comp hm)

end FengWangKac.Boltzmann
