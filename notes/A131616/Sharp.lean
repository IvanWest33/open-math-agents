import Leading

namespace LeadingSix

private def Bounds (k l u e : ℕ) := l*10^e ≤ 3^k ∧ 3^k ≤ u*10^e

private theorem square_bounds {k l u e : ℕ} (b l' u' s : ℕ) (h : Bounds k l u e)
    (hl : l'*10^s ≤ l^2 * 3^b) (hu : u^2 * 3^b ≤ u'*10^s) :
    Bounds (2*k+b) l' u' (2*e+s) := by
  unfold Bounds at h ⊢
  rw [pow_add, pow_add, show 2*k=k*2 by omega, show 2*e=e*2 by omega,
    pow_mul, pow_mul]
  constructor
  · calc
      _ = (l'*10^s)*(10^e)^2 := by ring
      _ ≤ (l^2*3^b)*(10^e)^2 := Nat.mul_le_mul_right _ hl
      _ = (l*10^e)^2*3^b := by ring
      _ ≤ _ := by gcongr; exact h.1
  · calc
      _ ≤ (u*10^e)^2*3^b := by gcongr; exact h.2
      _ = (u^2*3^b)*(10^e)^2 := by ring
      _ ≤ (u'*10^s)*(10^e)^2 := Nat.mul_le_mul_right _ hu
      _ = _ := by ring

private theorem square_cert (k l u e k' e' b l' u' s : ℕ)
    (h : Bounds k l u e) (hk : 2*k+b = k') (he : 2*e+s = e')
    (hl : l'*10^s ≤ l^2*3^b) (hu : u^2*3^b ≤ u'*10^s) : Bounds k' l' u' e' := by
  rw [← hk, ← he]
  exact square_bounds b l' u' s h hl hu

set_option maxHeartbeats 2000000 in
private theorem starting_power : Bounds 1000000081 2325327188680257228720 2325327188680288478928 477121272 := by
  have h0 : Bounds 0 1 1 0 := by norm_num [Bounds]
  have h1 := square_cert 0 1 1 0 1 0 1 3 3 0 h0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := square_cert 1 3 3 0 3 0 1 27 27 0 h1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 := square_cert 3 27 27 0 7 0 1 2187 2187 0 h2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h4 := square_cert 7 2187 2187 0 14 0 0 4782969 4782969 0 h3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 := square_cert 14 4782969 4782969 0 29 0 1 68630377364883 68630377364883 0 h4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h6 := square_cert 29 68630377364883 68630377364883 0 59 7 1 1413038609173873450476 1413038609173873450477 7 h5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h7 := square_cert 59 1413038609173873450476 1413038609173873450477 7 119 35 1 5990034333048104034706 5990034333048104034715 21 h6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h8 := square_cert 119 5990034333048104034706 5990034333048104034715 35 238 92 0 3588051131109504452789 3588051131109504452800 22 h7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h9 := square_cert 238 3588051131109504452789 3588051131109504452800 92 476 206 0 1287411091945619431237 1287411091945619431245 22 h8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h10 := square_cert 476 1287411091945619431237 1287411091945619431245 206 953 433 1 4972281958993836507520 4972281958993836507583 21 h9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h11 := square_cert 953 4972281958993836507520 4972281958993836507583 433 1907 888 1 7417076363920675330822 7417076363920675331011 22 h10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h12 := square_cert 1907 7417076363920675330822 7417076363920675331011 888 3814 1798 0 5501302178823074623832 5501302178823074624113 22 h11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h13 := square_cert 3814 5501302178823074623832 5501302178823074624113 1798 7629 3618 1 9079297698817052437849 9079297698817052438777 22 h12
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h14 := square_cert 7629 9079297698817052437849 9079297698817052438777 3618 15258 7258 0 8243364670374462384088 8243364670374462385774 22 h13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h15 := square_cert 15258 8243364670374462384088 8243364670374462385774 7258 30517 14539 1 2038591832663336066238 2038591832663336067073 23 h14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h16 := square_cert 30517 2038591832663336066238 2038591832663336067073 14539 61035 29100 1 1246756998060497759234 1246756998060497760256 22 h15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h17 := square_cert 61035 1246756998060497759234 1246756998060497760256 29100 122070 58221 0 1554403012212824013380 1554403012212824015929 21 h16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h18 := square_cert 122070 1554403012212824013380 1554403012212824015929 58221 244140 116463 0 2416168724376300718892 2416168724376300726818 21 h17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h19 := square_cert 244140 2416168724376300718892 2416168724376300726818 116463 488281 232948 1 1751361391396260069525 1751361391396260081017 22 h18
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h20 := square_cert 488281 1751361391396260069525 1751361391396260081017 232948 976562 465917 0 3067266723273444054279 3067266723273444094533 21 h19
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h21 := square_cert 976562 3067266723273444054279 3067266723273444094533 465917 1953125 931856 1 2822437545510183127697 2822437545510183201780 22 h20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h22 := square_cert 1953125 2822437545510183127697 2822437545510183201780 931856 3906250 1863733 0 7966153698305547054135 7966153698305547472325 21 h21
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h23 := square_cert 3906250 7966153698305547054135 7966153698305547472325 1863733 7812500 3727488 0 6345960474502714479451 6345960474502715145725 22 h22
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h24 := square_cert 7812500 6345960474502714479451 6345960474502715145725 3727488 15625001 7454999 1 1208136430318521513265 1208136430318521766955 23 h23
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h25 := square_cert 15625001 1208136430318521513265 1208136430318521766955 7454999 31250002 14910019 0 1459593634262779787929 1459593634262780400915 21 h24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h26 := square_cert 31250002 1459593634262779787929 1459593634262780400915 14910019 62500005 29820059 1 6391240731541288101837 6391240731541293470101 21 h25
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h27 := square_cert 62500005 6391240731541288101837 6391240731541293470101 29820059 125000010 59640140 0 4084795808851241948862 4084795808851248810837 22 h26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h28 := square_cert 125000010 4084795808851241948862 4084795808851248810837 59640140 250000020 119280302 0 1668555680000867195333 1668555680000872801287 22 h27
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h29 := square_cert 250000020 1668555680000867195333 1668555680000872801287 119280302 500000040 238560625 0 2784078057263156327397 2784078057263175035090 21 h28
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h30 := square_cert 500000040 2784078057263156327397 2784078057263175035090 238560625 1000000081 477121272 1 2325327188680257228720 2325327188680288478928 22 h29
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact h30

private def scales : List ℕ := [21, 259, 498, 737, 975, 1214, 1452, 1691, 1929, 2168, 2406, 2645, 2884, 3122, 3361, 3599, 3838, 4076, 4315, 4554, 4792, 5031, 5269, 5508]

private theorem checks : ∀ j : Fin 24, let q := scales[j.val]!
    let m := 3^(500*j.val)
    10^q ≤ 2325327188680257228720*m ∧ 2325327188680288478928*m < 10^(q+1) ∧
    (2325327188680288478928*m < 6*10^q ∨ 7*10^q ≤ 2325327188680257228720*m) := by decide +kernel

private theorem outside {n q : ℕ} (hn : 10^q ≤ n) (hx : n < 10^(q+1))
    (bad : n < 6*10^q ∨ 7*10^q ≤ n) (d : ℕ)
    (lo : 6*10^d ≤ n) (hi : n < 7*10^d) : False := by
  rcases lt_trichotomy d q with h | rfl | h
  · have hpow : 10^(d+1) ≤ 10^q := Nat.pow_le_pow_right (by decide) h
    rw [pow_succ] at hpow
    omega
  · omega
  · have hpow : 10^(q+1) ≤ 10^d := Nat.pow_le_pow_right (by decide) h
    omega

private theorem enclosure_nohit {k l u e q m d : ℕ} (bounds : Bounds k l u e)
    (ha : 10^q ≤ l*m) (hb : u*m < 10^(q+1))
    (hh : u*m < 6*10^q ∨ 7*10^q ≤ l*m)
    (h₁ : 6*10^d ≤ 3^k*m) (h₂ : 3^k*m < 7*10^d) : False := by
  let s := 10^e
  have sp : 0 < s := pow_pos (by decide) _
  obtain ⟨low,high⟩ := bounds
  have ll : (l*m)*s ≤ 3^k*m := by
    calc
      _ = (l*s)*m := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ low
  have uu : 3^k*m ≤ (u*m)*s := by
    calc
      _ ≤ (u*s)*m := Nat.mul_le_mul_right _ high
      _ = _ := by ac_rfl
  apply outside (q := q+e) (d := d) (n := 3^k*m) _ _ _ h₁ h₂
  · rw [pow_add]
    exact (Nat.mul_le_mul_right _ ha).trans ll
  · rw [show q+e+1=q+1+e by omega,pow_add 10 (q+1)]
    exact uu.trans_lt (Nat.mul_lt_mul_of_pos_right hb sp)
  · rw [pow_add]
    rcases hh with h|h
    · left
      simpa only [Nat.mul_assoc] using uu.trans_lt (Nat.mul_lt_mul_of_pos_right h sp)
    · right
      simpa only [Nat.mul_assoc] using (Nat.mul_le_mul_right _ h).trans ll

/-- In this specific orbit above one billion even 24 tries can miss a leading six. -/
theorem miss_first_24 (j : ℕ) (hj : j < 24) (d : ℕ) :
    ¬ (6*10^d ≤ 3^(1000000081+500*j) ∧ 3^(1000000081+500*j) < 7*10^d) := by
  have mm := checks ⟨j,hj⟩
  rw [pow_add]
  rintro ⟨h₁,h₂⟩
  exact @enclosure_nohit 1000000081 2325327188680257228720 2325327188680288478928 477121272 (scales[j]!) (3^(500*j)) d
    starting_power mm.1 mm.2.1 mm.2.2 h₁ h₂

theorem suffix_of_sharp_example (j : ℕ) : 3^(1000000081+500*j) % 10000 = 2803 := by
  have cyc : 3^500 ≡ 1 [MOD 10000] := by decide +kernel
  rw [show 1000000081+500*j=500*(2000000+j)+81 by omega,pow_add,pow_mul]
  calc
    _ = (1^(2000000+j)*3^81)%10000 := (cyc.pow _).mul_right _
    _ = 2803 := by rw [one_pow,one_mul]; decide +kernel

#print axioms miss_first_24
#print axioms suffix_of_sharp_example
end LeadingSix
