import FengWangKac.SharpProjectedCost

/-!
# Choice of scales for the sharp fluctuation estimate

All scales are chosen before the number of particles, the two
densities and the velocity cutoff. The exponential energy bound is
the only distributional parameter for the concentration arguments.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac.Sharp

variable {G H B K L c M : ℝ}

theorem exists_radial_scale (hB : 0 < B) (hc : 0 < c) (hM : 0 < M) (hK : 0 < K)
    (hL : 0 < L) : ∃ a D, RadialScale B K L c M a D := by
  let a := c / (4*B)
  have ha : 0 < a := by unfold a; positivity
  let d := 2*((2*B)^2*(6/c)^3)*M + 2*B*(K+L)/(4*a)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨a,√d,hB,ha,sqrt_pos.mpr hd,?_,?_,?_⟩
  · unfold a
    apply le_of_eq
    field_simp
    ring
  · rw [sq_sqrt hd.le]
    exact le_add_of_nonneg_right (by positivity)
  rw [sq_sqrt hd.le,mul_comm (4*a),← div_le_iff₀ (by positivity : 0 < 4*a)]
  exact le_add_of_nonneg_left (by positivity)

theorem vector_scale (G H : ℝ) (hc : 0 < c) (hM : 0 < M) (hK : 0 < K) :
    ∃ b > (0:ℝ), ∃ A > (0:ℝ), ∀ {N : ℕ}, 0 < N → ∀ f F,
      ExponentialEnergy f c M → FluxBounds f G H →
      EntropyPair (N := N) F (tensorDensity f) → ∀ R,
      EntropyCost F (tensorDensity f) (energyAverage (vectorExponent K b f R)) A := by
  have hp : 0 < centeredFluxBound |G| |H| c M := by unfold centeredFluxBound; positivity
  obtain ⟨a,D,s⟩ := exists_squareScale hp hc hM hK
  have hd := s.scale_pos
  refine ⟨squareTilt D, by unfold squareTilt; positivity,
    1 + |M/c * fixedPartitionBound (centeredFluxBound G H c M) D|,by positivity,?_⟩
  intro N hN f F e h he R
  rw [abs_of_nonneg h.gradient_nonneg,abs_of_nonneg h.hessian_nonneg] at s
  have ht := (vector_conditional h e s R N).entropy he hN
  exact EntropyCost.of_bound he ht.1 ht.2

theorem radial_scale (G H : ℝ) (hc : 0 < c) (hM : 0 < M) (hK : 0 < K)
    (hL : 0 < L) (hB : 0 < B) :
    ∃ r > (0:ℝ), ∃ A > (0:ℝ), ∀ {N : ℕ}, 0 < N → ∀ f F,
      ExponentialEnergy f c M → FluxBounds f G H →
      EntropyPair (N := N) F (tensorDensity f) → ∀ R, RadialBound f G H R B →
      EntropyCost F (tensorDensity f) (energyAverage (radialExponent K L r f R)) A := by
  obtain ⟨a,D,s⟩ := exists_radial_scale hB hc hM hK hL
  have hd := s.var
  refine ⟨radialTilt D,by unfold radialTilt; positivity,
    1 + |M/c * radialConstant B D|,by positivity,?_⟩
  intro N hN f F e h he R hb
  have ht := (radial_conditional h hb e s N).entropy he hN
  exact EntropyCost.of_bound he ht.1 ht.2

theorem crowd_scale (hc : 0 < c) (hM : 0 < M) :
    ∃ L > (0:ℝ), ∃ A > (0:ℝ), ∀ {N : ℕ}, 0 < N → ∀ f F,
      ExponentialEnergy f c M → (∀ v, 0 < f v) →
      EntropyPair (N := N) F (tensorDensity f) → ∀ K, Function.support F ⊆ lowEnergy K N →
      EntropyCost F (tensorDensity f) (crowdedEnergy L) A := by
  let b := c/6
  have hb : 0 < b := by unfold b; positivity
  let L := (1+4/(3*b))*M/b
  have hL : (1+4/(3*b))*M ≤ b*L := by unfold L; rw [mul_div_cancel₀ _ hb.ne']
  refine ⟨L,by unfold L; positivity,b⁻¹*(1+|seriesBound b|),by positivity,?_⟩
  intro N hN f F e hp he K hs
  have hh := crowded_estimate hb (by unfold b; linarith) hL e hp hN he hs
  refine ⟨crowded_integrable he hs L,?_⟩
  rw [mul_assoc,le_inv_mul_iff₀ hb]
  refine hh.trans ?_
  linarith only [le_abs_self (seriesBound b),
    mul_nonneg (abs_nonneg (seriesBound b)) (mul_nonneg (Nat.cast_nonneg N) he.entropy_nonneg)]

end FengWangKac.Sharp
