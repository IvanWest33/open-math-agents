import PrimeChains
import Mathlib.NumberTheory.LucasPrimality

/-!
# Prime divisors of the odd exponent from 1201 to 2000

The divisor candidates come from the Cunningham Project's November 2026 table 2+(odd)
and FactorDB's entries for 2^q+1. All divisibility, primality and interval claims are
proved below. PrimeChains.lean contains the earlier 21 certificates.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OddSeed

namespace OddSeedWindow

private theorem residue_ne_one {p g k v : ℕ}
    (eqn : (g : ZMod p)^k = (v : ZMod p)) (ne : v % p ≠ 1 % p) :
    (g : ZMod p)^k ≠ 1 := eqn ▸ zmod_ne_one ne

private theorem from_factors {p g : ℕ} (L : List ℕ)
    (prod : p - 1 = L.prod) (full : (g : ZMod p)^(p-1) = 1)
    (test : ∀ r ∈ L, Nat.Prime r ∧ (g : ZMod p)^((p-1)/r) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p (g : ZMod p) full
  intro q hq hd
  rw [prod] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨hp, ht⟩ := test r hr
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqr ▸ ht

theorem prime_102725010187 : Nat.Prime 102725010187 := by
  apply from_factors (g := 3) [2, 3, 17, 31, 1321, 24593] (by decide)
  · change (3 : ZMod 102725010187)^102725010186 = 1
    reduce_mod_char
  · intro r hr
    have hr' : r ∈ ([2, 3, 17, 31, 1321, 24593] : List ℕ) := by simpa [or_assoc, or_left_comm, or_comm] using hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 51362505093) (v := 102725010186)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 34241670062) (v := 44819576116)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 6042647658) (v := 36836075074)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 3313710006) (v := 73669771616)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 77763066) (v := 99031084524)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 4177002) (v := 74232907376)
        (by push_cast; reduce_mod_char) (by decide)⟩

theorem prime_52447489 : Nat.Prime 52447489 := by
  apply from_factors (g := 7) [2, 2, 2, 2, 2, 2, 2, 2, 3, 47, 1453] (by decide)
  · change (7 : ZMod 52447489)^52447488 = 1
    reduce_mod_char
  · intro r hr
    have hr' : r ∈ ([2, 3, 47, 1453] : List ℕ) := by simpa [or_assoc, or_left_comm, or_comm] using hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num1, residue_ne_one (g := 7) (k := 26223744) (v := 52447488)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 7) (k := 17482496) (v := 6872741)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 7) (k := 1115904) (v := 27573120)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 7) (k := 36096) (v := 21349232)
        (by push_cast; reduce_mod_char) (by decide)⟩

theorem prime_1151642337187 : Nat.Prime 1151642337187 := by
  apply from_factors (g := 3) [2, 3, 11, 11, 443, 1657, 2161] (by decide)
  · change (3 : ZMod 1151642337187)^1151642337186 = 1
    reduce_mod_char
  · intro r hr
    have hr' : r ∈ ([2, 3, 11, 443, 1657, 2161] : List ℕ) := by simpa [or_assoc, or_left_comm, or_comm] using hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 575821168593) (v := 1151642337186)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 383880779062) (v := 596570902570)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 104694757926) (v := 1018966591018)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 2599644102) (v := 921744124964)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 695016498) (v := 557996861701)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 532921026) (v := 717152626541)
        (by push_cast; reduce_mod_char) (by decide)⟩

theorem prime_3797441 : Nat.Prime 3797441 := by
  apply from_factors (g := 3) [2, 2, 2, 2, 2, 2, 5, 11867] (by decide)
  · change (3 : ZMod 3797441)^3797440 = 1
    reduce_mod_char
  · intro r hr
    have hr' : r ∈ ([2, 5, 11867] : List ℕ) := by simpa [or_assoc, or_left_comm, or_comm] using hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 1898720) (v := 3797440)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 759488) (v := 3340911)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 320) (v := 3176068)
        (by push_cast; reduce_mod_char) (by decide)⟩

theorem prime_71321113 : Nat.Prime 71321113 := by
  apply from_factors (g := 5) [2, 2, 2, 3, 3, 541, 1831] (by decide)
  · change (5 : ZMod 71321113)^71321112 = 1
    reduce_mod_char
  · intro r hr
    have hr' : r ∈ ([2, 3, 541, 1831] : List ℕ) := by simpa [or_assoc, or_left_comm, or_comm] using hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num1, residue_ne_one (g := 5) (k := 35660556) (v := 71321112)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 5) (k := 23773704) (v := 28694684)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 5) (k := 131832) (v := 23260472)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 5) (k := 38952) (v := 15023301)
        (by push_cast; reduce_mod_char) (by decide)⟩

theorem prime_1743761079881 : Nat.Prime 1743761079881 := by
  apply from_factors (g := 3) [2, 2, 2, 5, 881, 883, 56039] (by decide)
  · change (3 : ZMod 1743761079881)^1743761079880 = 1
    reduce_mod_char
  · intro r hr
    have hr' : r ∈ ([2, 5, 881, 883, 56039] : List ℕ) := by simpa [or_assoc, or_left_comm, or_comm] using hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 871880539940) (v := 1743761079880)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 348752215976) (v := 345642105673)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 1979297480) (v := 128449706715)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 1974814360) (v := 857939695281)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 31116920) (v := 174197539604)
        (by push_cast; reduce_mod_char) (by decide)⟩

theorem prime_2193521580602679261931 : Nat.Prime 2193521580602679261931 := by
  apply from_factors (g := 17) [2, 3, 5, 61, 367, 1873, 1743761079881] (by decide)
  · change (17 : ZMod 2193521580602679261931)^2193521580602679261930 = 1
    reduce_mod_char
  · intro r hr
    have hr' : r ∈ ([2, 3, 5, 61, 367, 1873, 1743761079881] : List ℕ) := by simpa [or_assoc, or_left_comm, or_comm] using hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num1, residue_ne_one (g := 17) (k := 1096760790301339630965) (v := 2193521580602679261930)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 17) (k := 731173860200893087310) (v := 1779854178795095366845)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 17) (k := 438704316120535852386) (v := 1861089940684191162619)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 17) (k := 35959370173814414130) (v := 816843671997210387805)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 17) (k := 5976898039789316790) (v := 782260648786239939445)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 17) (k := 1171127378858878410) (v := 2174803005295780968135)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨prime_1743761079881, residue_ne_one (g := 17) (k := 1257925530) (v := 837839959672723047146)
        (by push_cast; reduce_mod_char) (by decide)⟩

theorem prime_10873451 : Nat.Prime 10873451 := by
  apply from_factors (g := 2) [2, 5, 5, 7, 47, 661] (by decide)
  · change (2 : ZMod 10873451)^10873450 = 1
    reduce_mod_char
  · intro r hr
    have hr' : r ∈ ([2, 5, 7, 47, 661] : List ℕ) := by simpa [or_assoc, or_left_comm, or_comm] using hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num1, residue_ne_one (g := 2) (k := 5436725) (v := 10873450)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 2) (k := 2174690) (v := 7503091)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 2) (k := 1553350) (v := 2807696)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 2) (k := 231350) (v := 10355856)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 2) (k := 16450) (v := 1089090)
        (by push_cast; reduce_mod_char) (by decide)⟩

theorem prime_1522229335747 : Nat.Prime 1522229335747 := by
  apply from_factors (g := 3) [2, 3, 7, 1699, 1879, 11353] (by decide)
  · change (3 : ZMod 1522229335747)^1522229335746 = 1
    reduce_mod_char
  · intro r hr
    have hr' : r ∈ ([2, 3, 7, 1699, 1879, 11353] : List ℕ) := by simpa [or_assoc, or_left_comm, or_comm] using hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 761114667873) (v := 1522229335746)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 507409778582) (v := 1009600035191)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 217461333678) (v := 171775291647)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 895956054) (v := 700482203642)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 810127374) (v := 90399066848)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 134081682) (v := 2538706827)
        (by push_cast; reduce_mod_char) (by decide)⟩

theorem prime_8332469771 : Nat.Prime 8332469771 := by
  apply from_factors (g := 2) [2, 5, 41, 839, 24223] (by decide)
  · change (2 : ZMod 8332469771)^8332469770 = 1
    reduce_mod_char
  · intro r hr
    have hr' : r ∈ ([2, 5, 41, 839, 24223] : List ℕ) := by simpa [or_assoc, or_left_comm, or_comm] using hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num1, residue_ne_one (g := 2) (k := 4166234885) (v := 8332469770)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 2) (k := 1666493954) (v := 1153221062)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 2) (k := 203230970) (v := 3786901452)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 2) (k := 9931430) (v := 6762022293)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 2) (k := 343990) (v := 8140690013)
        (by push_cast; reduce_mod_char) (by decide)⟩

theorem prime_149239540543549140033403 : Nat.Prime 149239540543549140033403 := by
  apply from_factors (g := 3) [2, 3, 1999, 6151, 242773, 8332469771] (by decide)
  · change (3 : ZMod 149239540543549140033403)^149239540543549140033402 = 1
    reduce_mod_char
  · intro r hr
    have hr' : r ∈ ([2, 3, 1999, 6151, 242773, 8332469771] : List ℕ) := by simpa [or_assoc, or_left_comm, or_comm] using hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 74619770271774570016701) (v := 149239540543549140033402)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 49746513514516380011134) (v := 115054619305609284575278)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 74657098821185162598) (v := 81966625649874273115535)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 24262646812477506102) (v := 45411923459098408031338)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 3) (k := 614728740607683474) (v := 117188846406146921264008)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨prime_8332469771, residue_ne_one (g := 3) (k := 17910600895662) (v := 133684729703146874699319)
        (by push_cast; reduce_mod_char) (by decide)⟩

theorem prime_118241447 : Nat.Prime 118241447 := by
  apply from_factors (g := 5) [2, 19, 211, 14747] (by decide)
  · change (5 : ZMod 118241447)^118241446 = 1
    reduce_mod_char
  · intro r hr
    have hr' : r ∈ ([2, 19, 211, 14747] : List ℕ) := by simpa [or_assoc, or_left_comm, or_comm] using hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num1, residue_ne_one (g := 5) (k := 59120723) (v := 118241446)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 5) (k := 6223234) (v := 91806023)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 5) (k := 560386) (v := 47839052)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 5) (k := 8018) (v := 69927977)
        (by push_cast; reduce_mod_char) (by decide)⟩

theorem prime_87238974742151728369 : Nat.Prime 87238974742151728369 := by
  apply from_factors (g := 7) [2, 2, 2, 2, 3, 73, 1471, 143141, 118241447] (by decide)
  · change (7 : ZMod 87238974742151728369)^87238974742151728368 = 1
    reduce_mod_char
  · intro r hr
    have hr' : r ∈ ([2, 3, 73, 1471, 143141, 118241447] : List ℕ) := by simpa [or_assoc, or_left_comm, or_comm] using hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num1, residue_ne_one (g := 7) (k := 43619487371075864184) (v := 87238974742151728368)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 7) (k := 29079658247383909456) (v := 29589418425245002948)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 7) (k := 1195054448522626416) (v := 9591404452114663413)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 7) (k := 59305897173454608) (v := 70505929650618805867)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨by norm_num1, residue_ne_one (g := 7) (k := 609461822553648) (v := 11521107946313617260)
        (by push_cast; reduce_mod_char) (by decide)⟩
    · exact ⟨prime_118241447, residue_ne_one (g := 7) (k := 737803680144) (v := 8358339461041970100)
        (by push_cast; reduce_mod_char) (by decide)⟩

end OddSeedWindow
