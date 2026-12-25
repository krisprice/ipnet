//! A private parser implementation of IPv4 and IPv6 network addresses.

use core::fmt;
use core::str::FromStr;
#[cfg(not(feature = "std"))]
use core::error::Error;
#[cfg(feature = "std")]
use std::error::Error;
#[cfg(not(feature = "std"))]
use core::net::{Ipv4Addr, Ipv6Addr};
#[cfg(feature = "std")]
use std::net::{Ipv4Addr, Ipv6Addr};

use crate::ipnet::{IpNet, Ipv4Net, Ipv6Net};

#[inline]
fn split_prefix_v4(s: &str) -> Option<(&str, u8)> {
    let b = s.as_bytes();
    let len = b.len();
    if len >= 2 && b[len - 2] == b'/' {
        let d = b[len - 1].wrapping_sub(b'0');
        if d <= 9 {
            return Some((&s[..len - 2], d));
        }
    } else if len >= 3 && b[len - 3] == b'/' {
        let d0 = b[len - 2].wrapping_sub(b'0');
        let d1 = b[len - 1].wrapping_sub(b'0');
        if d0 <= 9 && d1 <= 9 {
            let val = d0 * 10 + d1;
            if val <= 32 {
                return Some((&s[..len - 3], val));
            }
        }
    }
    None
}

#[inline]
fn split_prefix_v6(s: &str) -> Option<(&str, u8)> {
    let b = s.as_bytes();
    let len = b.len();
    if len >= 2 && b[len - 2] == b'/' {
        let d = b[len - 1].wrapping_sub(b'0');
        if d <= 9 {
            return Some((&s[..len - 2], d));
        }
    } else if len >= 3 && b[len - 3] == b'/' {
        let d0 = b[len - 2].wrapping_sub(b'0');
        let d1 = b[len - 1].wrapping_sub(b'0');
        if d0 <= 9 && d1 <= 9 {
            return Some((&s[..len - 3], d0 * 10 + d1));
        }
    } else if len >= 4 && b[len - 4] == b'/' {
        let d0 = b[len - 3].wrapping_sub(b'0');
        let d1 = b[len - 2].wrapping_sub(b'0');
        let d2 = b[len - 1].wrapping_sub(b'0');
        if d0 <= 9 && d1 <= 9 && d2 <= 9 {
            let val = (d0 as u16) * 100 + (d1 as u16) * 10 + (d2 as u16);
            if val <= 128 {
                return Some((&s[..len - 4], val as u8));
            }
        }
    }
    None
}

impl FromStr for IpNet {
    type Err = AddrParseError;
    fn from_str(s: &str) -> Result<IpNet, AddrParseError> {
        let b = s.as_bytes();
        // Every valid IPv4 CIDR is at least 9 bytes ("0.0.0.0/0"), does not
        // start with ':', and has '.' at index 1, 2, or 3. No valid IPv6 CIDR
        // (including "::1.2.3.4/128", which starts with ':') matches this.
        if b.len() >= 9 && b[0] != b':' && (b[1] == b'.' || b[2] == b'.' || b[3] == b'.') {
            Ipv4Net::from_str(s).map(IpNet::V4)
        } else {
            Ipv6Net::from_str(s).map(IpNet::V6)
        }
    }
}

impl FromStr for Ipv4Net {
    type Err = AddrParseError;
    fn from_str(s: &str) -> Result<Ipv4Net, AddrParseError> {
        let (addr_str, prefix_len) = split_prefix_v4(s).ok_or(AddrParseError(()))?;
        let addr = Ipv4Addr::from_str(addr_str).map_err(|_| AddrParseError(()))?;
        Ok(Ipv4Net::new(addr, prefix_len).unwrap())
    }
}

impl FromStr for Ipv6Net {
    type Err = AddrParseError;
    fn from_str(s: &str) -> Result<Ipv6Net, AddrParseError> {
        let (addr_str, prefix_len) = split_prefix_v6(s).ok_or(AddrParseError(()))?;
        let addr = Ipv6Addr::from_str(addr_str).map_err(|_| AddrParseError(()))?;
        Ok(Ipv6Net::new(addr, prefix_len).unwrap())
    }
}

/// An error which can be returned when parsing an IP network address.
///
/// This error is used as the error type for the [`FromStr`] implementation for
/// [`IpNet`], [`Ipv4Net`], and [`Ipv6Net`].
///
/// [`FromStr`]: https://doc.rust-lang.org/std/str/trait.FromStr.html
/// [`IpNet`]: enum.IpNet.html
/// [`Ipv4Net`]: struct.Ipv4Net.html
/// [`Ipv6Net`]: struct.Ipv6Net.html
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AddrParseError(());

impl fmt::Display for AddrParseError {
    fn fmt(&self, fmt: &mut fmt::Formatter) -> fmt::Result {
        fmt.write_str("invalid IP address syntax")
    }
}

impl Error for AddrParseError {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_valid_ipv4_and_ipv6_edge_cases() {
        for (input, expected_prefix) in [
            ("0.0.0.0/0", 0u8),
            ("1.2.3.4/9", 9),
            ("10.0.0.0/08", 8),
            ("10.0.0.0/00", 0),
            ("192.168.1.0/24", 24),
            ("255.255.255.255/32", 32),
        ] {
            let v4: Ipv4Net = input.parse().expect(input);
            assert_eq!(v4.prefix_len(), expected_prefix);
            let ip: IpNet = input.parse().expect(input);
            assert_eq!(ip, IpNet::V4(v4));
        }

        for (input, expected_prefix) in [
            ("::/0", 0u8),
            ("::/000", 0),
            ("::1/9", 9),
            ("::1/64", 64),
            ("2001:db8::/064", 64),
            ("2001:db8::/99", 99),
            ("2001:db8::/100", 100),
            ("::1.2.3.4/128", 128),
            ("::ffff:192.0.2.1/128", 128),
            ("1::1.2.3.4/128", 128),
            ("ffff:ffff:ffff:ffff:ffff:ffff:ffff:ffff/128", 128),
        ] {
            let v6: Ipv6Net = input.parse().expect(input);
            assert_eq!(v6.prefix_len(), expected_prefix);
            let ip: IpNet = input.parse().expect(input);
            assert_eq!(ip, IpNet::V6(v6));
        }
    }

    #[test]
    fn reject_invalid_cidrs() {
        for invalid in [
            "",
            "/",
            "/8",
            "/64",
            "10.0.0.0",
            "10.0.0.0/",
            "10.0.0.0/33",
            "10.0.0.0/008",
            "10.0.0.0/+8",
            "10.0.0.0/-1",
            "10.0.0.0/ 8",
            "10.0.0.0/8 ",
            " 10.0.0.0/8",
            "10.0.0.0//8",
            "10.0.0.0/8/1",
            "10.0.0.0/²",
            "01.0.0.0/8",
            "192.168.01.0/24",
            "é.0.0.0/8",
            "::1",
            "::1/",
            "::1/129",
            "::1/0064",
            "::1/+64",
            "::1/-1",
            "::1/64 ",
            "::1//64",
            "fe80::1%eth0/64",
            "[::1]/128",
        ] {
            assert!(invalid.parse::<Ipv4Net>().is_err(), "Ipv4Net accepted {:?}", invalid);
            assert!(invalid.parse::<Ipv6Net>().is_err(), "Ipv6Net accepted {:?}", invalid);
            assert!(invalid.parse::<IpNet>().is_err(), "IpNet accepted {:?}", invalid);
        }
    }
}
